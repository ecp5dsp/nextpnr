/*
 *  nextpnr -- Next Generation Place and Route
 *
 *  Copyright (C) 2018  gatecat <gatecat@ds0.me>
 *
 *  Permission to use, copy, modify, and/or distribute this software for any
 *  purpose with or without fee is hereby granted, provided that the above
 *  copyright notice and this permission notice appear in all copies.
 *
 *  THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
 *  WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
 *  MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
 *  ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 *  WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
 *  ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
 *  OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 *
 */

#include "cells.h"
#include "design_utils.h"
#include "log.h"
#include "nextpnr.h"
#include "timing.h"
#include "util.h"
NEXTPNR_NAMESPACE_BEGIN

inline NetInfo *port_or_nullptr(const CellInfo *cell, IdString name)
{
    auto found = cell->ports.find(name);
    if (found == cell->ports.end())
        return nullptr;
    return found->second.net;
}

bool Arch::slices_compatible(LogicTileStatus *lts) const
{
    if (lts == nullptr)
        return true;
    for (int sl = 0; sl < 4; sl++) {
        if (!lts->slices[sl].dirty) {
            if (!lts->slices[sl].valid)
                return false;
            continue;
        }
        lts->slices[sl].dirty = false;
        lts->slices[sl].valid = false;
        bool found_ff = false;
        uint8_t last_ff_flags = 0;
        IdString last_ce_sig;
        bool ramw_used = false;
        if (sl == 2 && lts->cells[((sl * 2) << lc_idx_shift) | BEL_RAMW] != nullptr)
            ramw_used = true;
        for (int l = 0; l < 2; l++) {
            bool comb_m_used = false;
            CellInfo *comb = lts->cells[((sl * 2 + l) << lc_idx_shift) | BEL_COMB];
            if (comb != nullptr) {
                uint8_t flags = comb->combInfo.flags;
                if (ramw_used && !(flags & ArchCellInfo::COMB_RAMW_BLOCK))
                    return false;
                if (flags & ArchCellInfo::COMB_MUX5) {
                    // MUX5 uses M signal and must be in LC 0
                    comb_m_used = true;
                    if (l != 0)
                        return false;
                }
                if (flags & ArchCellInfo::COMB_MUX6) {
                    // MUX6+ uses M signal and must be in LC 1
                    comb_m_used = true;
                    if (l != 1)
                        return false;
                    if (comb->combInfo.mux_fxad != nullptr &&
                        (comb->combInfo.mux_fxad->combInfo.flags & ArchCellInfo::COMB_MUX5)) {
                        // LUT6 structure must be rooted at SLICE 0 or 2
                        if (sl != 0 && sl != 2)
                            return false;
                    }
                }
                // LUTRAM must be in bottom two SLICEs only
                if ((flags & ArchCellInfo::COMB_LUTRAM) && (sl > 1))
                    return false;
                if (l == 1) {
                    // Carry usage must be the same for LCs 0 and 1 in a SLICE
                    CellInfo *comb0 = lts->cells[((sl * 2 + 0) << lc_idx_shift) | BEL_COMB];
                    if (comb0 &&
                        ((comb0->combInfo.flags & ArchCellInfo::COMB_CARRY) != (flags & ArchCellInfo::COMB_CARRY)))
                        return false;
                }
            }

            CellInfo *ff = lts->cells[((sl * 2 + l) << lc_idx_shift) | BEL_FF];
            if (ff != nullptr) {
                uint8_t flags = ff->ffInfo.flags;
                if (comb_m_used && (flags & ArchCellInfo::FF_M_USED))
                    return false;
                if (found_ff) {
                    if ((flags & ArchCellInfo::FF_GSREN) != (last_ff_flags & ArchCellInfo::FF_GSREN))
                        return false;
                    if ((flags & ArchCellInfo::FF_CECONST) != (last_ff_flags & ArchCellInfo::FF_CECONST))
                        return false;
                    if ((flags & ArchCellInfo::FF_CEINV) != (last_ff_flags & ArchCellInfo::FF_CEINV))
                        return false;
                    if (ff->ffInfo.ce_sig != last_ce_sig)
                        return false;
                } else {
                    found_ff = true;
                    last_ff_flags = flags;
                    last_ce_sig = ff->ffInfo.ce_sig;
                }
            }
        }

        lts->slices[sl].valid = true;
    }
    if (lts->tile_dirty) {
        bool found_global_ff = false;
        bool found_global_dpram = false;
        bool global_lsrinv = false;
        bool global_clkinv = false;
        bool global_async = false;

        IdString clk_sig, lsr_sig;

        lts->tile_dirty = false;
        lts->tile_valid = false;

#define CHECK_EQUAL(x, y)                                                                                              \
    do {                                                                                                               \
        if ((x) != (y))                                                                                                \
            return false;                                                                                              \
    } while (0)
        for (int i = 0; i < 8; i++) {
            if (i < 4) {
                // DPRAM
                CellInfo *comb = lts->cells[(i << lc_idx_shift) | BEL_COMB];
                if (comb != nullptr && (comb->combInfo.flags & ArchCellInfo::COMB_LUTRAM)) {
                    if (found_global_dpram) {
                        CHECK_EQUAL(bool(comb->combInfo.flags & ArchCellInfo::COMB_RAM_WCKINV), global_clkinv);
                        CHECK_EQUAL(bool(comb->combInfo.flags & ArchCellInfo::COMB_RAM_WREINV), global_lsrinv);
                    } else {
                        global_clkinv = bool(comb->combInfo.flags & ArchCellInfo::COMB_RAM_WCKINV);
                        global_lsrinv = bool(comb->combInfo.flags & ArchCellInfo::COMB_RAM_WREINV);
                        found_global_dpram = true;
                    }
                }
            }
            // FF
            CellInfo *ff = lts->cells[(i << lc_idx_shift) | BEL_FF];
            if (ff != nullptr) {
                if (found_global_dpram) {
                    CHECK_EQUAL(bool(ff->ffInfo.flags & ArchCellInfo::FF_CLKINV), global_clkinv);
                    CHECK_EQUAL(bool(ff->ffInfo.flags & ArchCellInfo::FF_LSRINV), global_lsrinv);
                }
                if (found_global_ff) {
                    CHECK_EQUAL(ff->ffInfo.clk_sig, clk_sig);
                    CHECK_EQUAL(ff->ffInfo.lsr_sig, lsr_sig);
                    CHECK_EQUAL(bool(ff->ffInfo.flags & ArchCellInfo::FF_CLKINV), global_clkinv);
                    CHECK_EQUAL(bool(ff->ffInfo.flags & ArchCellInfo::FF_LSRINV), global_lsrinv);
                    CHECK_EQUAL(bool(ff->ffInfo.flags & ArchCellInfo::FF_ASYNC), global_async);

                } else {
                    clk_sig = ff->ffInfo.clk_sig;
                    lsr_sig = ff->ffInfo.lsr_sig;
                    global_clkinv = bool(ff->ffInfo.flags & ArchCellInfo::FF_CLKINV);
                    global_lsrinv = bool(ff->ffInfo.flags & ArchCellInfo::FF_LSRINV);
                    global_async = bool(ff->ffInfo.flags & ArchCellInfo::FF_ASYNC);
                    found_global_ff = true;
                }
            }
        }
#undef CHECK_EQUAL
        lts->tile_valid = true;
    } else {
        if (!lts->tile_valid)
            return false;
    }

    return true;
}

bool Arch::isBelLocationValid(BelId bel, bool explain_invalid) const
{
    IdString bel_type = getBelType(bel);
    if (bel_type.in(id_TRELLIS_COMB, id_TRELLIS_FF, id_TRELLIS_RAMW)) {
        return slices_compatible(tile_status.at(tile_index(bel)).lts);
    } else {
        CellInfo *cell = getBoundBelCell(bel);
        if (cell == nullptr) {
            return true;
        } else if (cell->type.in(id_DCUA, id_EXTREFB, id_PCSCLKDIV)) {
            return args.type != ArchArgs::LFE5U_25F && args.type != ArchArgs::LFE5U_45F &&
                   args.type != ArchArgs::LFE5U_85F;
        } else if (cell->type.in(id_MULT18X18D, id_ALU54B, id_PRADD18A)) {
            if (cell->type == id_PRADD18A && ((getBelLocation(bel).z & 3) == 0) !=
                                                     (str_or_default(cell->params, id_FB_MUX, "SHIFT") == "DISABLED"))
                return false;
            return is_dsp_half_mode_valid(cell) && is_dsp_location_valid(cell) && is_dsp_cib_valid(cell);
        } else if (cell->type.in(id_MULT9X9D, id_ALU24B, id_PRADD9A)) {
            if (cell->type == id_PRADD9A && ((getBelLocation(bel).z & 3) == 0) !=
                                                    (str_or_default(cell->params, id_FB_MUX, "SHIFT") == "DISABLED"))
                return false;
            return is_dsp_half_mode_valid(cell) && is_dsp9_pair_valid(cell) && is_dsp_location_valid(cell) &&
                   is_dsp_cib_valid(cell);
        } else {
            return true;
        }
    }
}

std::vector<Loc> Arch::dsp_block_bels(int block_x, int block_y) const
{
    std::vector<Loc> locs;
    for (int dx : {0, 1, 3, 4, 5, 7})
        locs.emplace_back(block_x + dx, block_y, dx);
    for (int dx : {0, 1, 4, 5})
        locs.emplace_back(block_x + dx, block_y, dx + 8);
    for (int dx : {0, 1, 4, 5})
        for (int z : {16, 24, 32, 40})
            locs.emplace_back(block_x + dx, block_y, z + dx);
    for (int dx : {2, 6})
        locs.emplace_back(block_x + dx, block_y, 16 + dx);
    for (int dx : {3, 7})
        locs.emplace_back(block_x + dx, block_y, 24 + dx);
    return locs;
}

void Arch::init_dsp_block_cols()
{
    dsp_block_cols.clear();
    for (BelId bel : getBels()) {
        Loc loc = getBelLocation(bel);
        if (getBelType(bel) == id_MULT18X18D && loc.z == 0)
            dsp_block_cols[loc.y].push_back(loc.x);
    }
    for (auto &row : dsp_block_cols)
        std::sort(row.second.begin(), row.second.end());
}

bool Arch::dsp_link_loc(Loc from, DspLink kind, bool reverse, int dx, int dz, Loc &to) const
{
    if (kind == DSP_LINK_OFFSET) {
        to = reverse ? Loc(from.x - dx, from.y, from.z - dz) : Loc(from.x + dx, from.y, from.z + dz);
        return true;
    }
    struct Step
    {
        int from_col, block_step, to_col;
    };
    static const std::vector<Step> mult_a = {{0, 0, 1}, {4, 0, 5}};
    static const std::vector<Step> mult_b = {{0, 0, 1}, {1, 0, 4}, {4, 0, 5}, {5, 1, 0}};
    static const std::vector<Step> pradd_b = {{1, 0, 0}, {4, 0, 1}, {5, 0, 4}, {0, -1, 5}};
    static const std::vector<Step> cin = {{2, 0, 6}, {3, 0, 7}, {6, 1, 2}, {7, 1, 3}};
    static const std::vector<Step> cfb = {{6, 0, 2}, {7, 0, 3}};
    const std::vector<Step> &steps = kind == DSP_LINK_MULT_B    ? mult_b
                                     : kind == DSP_LINK_PRADD_B ? pradd_b
                                     : kind == DSP_LINK_CIN     ? cin
                                     : kind == DSP_LINK_CFB     ? cfb
                                                                : mult_a;
    auto row = dsp_block_cols.find(from.y);
    if (row == dsp_block_cols.end())
        return false;
    const std::vector<int> &cols = row->second;
    int col = from.z & 7;
    auto it = std::lower_bound(cols.begin(), cols.end(), from.x - col);
    if (it == cols.end() || *it != from.x - col)
        return false;
    int block = int(it - cols.begin());
    for (const Step &s : steps) {
        if ((reverse ? s.to_col : s.from_col) != col)
            continue;
        int next = block + (reverse ? -s.block_step : s.block_step);
        if (next < 0 || next >= int(cols.size()))
            return false;
        int new_col = reverse ? s.from_col : s.to_col;
        to = Loc(cols.at(next) + new_col, from.y, from.z - col + new_col);
        return true;
    }
    return false;
}

bool Arch::getClusterPlacement(ClusterId cluster, BelId root_bel,
                               std::vector<std::pair<CellInfo *, BelId>> &placement) const
{
    auto found = dsp_clusters.find(cluster);
    if (found == dsp_clusters.end())
        return BaseArch::getClusterPlacement(cluster, root_bel, placement);
    const DspCluster &dc = found->second;
    placement.clear();
    if (root_bel == BelId() || !isValidBelForCellType(dc.cells.at(0)->type, root_bel))
        return false;
    std::vector<Loc> locs(dc.cells.size());
    locs.at(0) = getBelLocation(root_bel);
    placement.emplace_back(dc.cells.at(0), root_bel);
    for (size_t i = 0; i < dc.edges.size(); i++) {
        const DspClusterEdge &e = dc.edges.at(i);
        Loc loc;
        if (!dsp_link_loc(locs.at(e.from), e.kind, e.reverse, e.dx, e.dz, loc))
            return false;
        if (i + 1 < dc.cells.size()) {
            BelId bel = getBelByLocation(loc);
            if (bel == BelId() || !isValidBelForCellType(dc.cells.at(e.to)->type, bel))
                return false;
            for (auto &p : placement)
                if (p.second == bel)
                    return false;
            locs.at(e.to) = loc;
            placement.emplace_back(dc.cells.at(e.to), bel);
        } else if (loc != locs.at(e.to)) {
            return false;
        }
    }
    return true;
}

Loc Arch::getClusterOffset(const CellInfo *cell) const
{
    if (cell->cluster != ClusterId() && dsp_clusters.count(cell->cluster)) {
        const CellInfo *root = getClusterRootCell(cell->cluster);
        std::vector<std::pair<CellInfo *, BelId>> placement;
        if (root->bel != BelId() && getClusterPlacement(cell->cluster, root->bel, placement)) {
            Loc root_loc = getBelLocation(root->bel);
            for (auto &p : placement) {
                if (p.first == cell) {
                    Loc loc = getBelLocation(p.second);
                    return Loc(loc.x - root_loc.x, loc.y - root_loc.y, 0);
                }
            }
        }
    }
    return BaseArch::getClusterOffset(cell);
}

bool Arch::preplace_dsp_units(const std::vector<CellInfo *> &units, size_t next, const std::vector<BelId> &bels,
                              int &budget)
{
    if (next == units.size())
        return true;
    CellInfo *unit = units.at(next);
    std::vector<std::pair<CellInfo *, BelId>> placement;
    for (BelId bel : bels) {
        if (getBelType(bel) != unit->type || !checkBelAvail(bel))
            continue;
        if (--budget < 0)
            return false;
        placement.clear();
        if (unit->cluster != ClusterId()) {
            if (!getClusterPlacement(unit->cluster, bel, placement))
                continue;
        } else {
            placement.emplace_back(unit, bel);
        }
        bool free = true;
        for (auto &p : placement)
            free = free && checkBelAvail(p.second);
        if (!free)
            continue;
        for (auto &p : placement)
            bindBel(p.second, p.first, STRENGTH_WEAK);
        bool valid = true;
        pool<std::pair<int, int>> blocks;
        for (auto &p : placement) {
            Loc loc = getBelLocation(p.second);
            blocks.insert(std::make_pair(loc.x - (loc.z & 7), loc.y));
        }
        for (auto &block : blocks)
            for (Loc loc : dsp_block_bels(block.first, block.second)) {
                BelId other = getBelByLocation(loc);
                if (valid && other != BelId() && getBoundBelCell(other) != nullptr)
                    valid = isBelLocationValid(other);
            }
        if (valid && preplace_dsp_units(units, next + 1, bels, budget))
            return true;
        for (auto &p : placement)
            unbindBel(p.second);
        if (budget < 0)
            return false;
    }
    return false;
}

std::vector<CellInfo *> Arch::preplace_dsps()
{
    std::vector<CellInfo *> units, placed;
    dict<IdString, int> count;
    for (auto &cell : cells) {
        CellInfo *ci = cell.second.get();
        if (!ci->type.in(id_MULT18X18D, id_ALU54B, id_PRADD18A, id_MULT9X9D, id_ALU24B, id_PRADD9A))
            continue;
        if (ci->bel != BelId() || ci->attrs.count(id_BEL))
            return placed;
        count[ci->type]++;
        if (ci->cluster == ClusterId() || getClusterRootCell(ci->cluster) == ci)
            units.push_back(ci);
    }
    auto n = [&](IdString t) { return count.count(t) ? count.at(t) : 0; };
    auto halves = [](int cells, int per_half) { return (cells + per_half - 1) / per_half; };
    int need = std::max({halves(n(id_MULT18X18D), 2), n(id_ALU54B), halves(n(id_PRADD18A), 2)}) +
               std::max({halves(n(id_MULT9X9D), 4), halves(n(id_ALU24B), 2), halves(n(id_PRADD9A), 4)});
    std::vector<BelId> bels;
    int have = 0;
    for (BelId bel : getBels()) {
        IdString type = getBelType(bel);
        if (type == id_ALU54B)
            have++;
        if (type.in(id_MULT18X18D, id_ALU54B, id_PRADD18A, id_MULT9X9D, id_ALU24B, id_PRADD9A))
            bels.push_back(bel);
    }
    if (units.empty() || need < have - 1)
        return placed;
    std::sort(bels.begin(), bels.end(), [&](BelId a, BelId b) {
        Loc la = getBelLocation(a), lb = getBelLocation(b);
        return std::make_tuple(la.y, la.x - (la.z & 7), la.z & 4, la.x, la.z) <
               std::make_tuple(lb.y, lb.x - (lb.z & 7), lb.z & 4, lb.x, lb.z);
    });
    auto size = [&](CellInfo *ci) {
        return ci->cluster == ClusterId() ? 1 : int(ci->constr_children.size()) + 1;
    };
    auto nine = [](CellInfo *ci) { return ci->type.in(id_MULT9X9D, id_ALU24B, id_PRADD9A); };
    std::stable_sort(units.begin(), units.end(), [&](CellInfo *a, CellInfo *b) {
        return std::make_tuple(nine(a), -size(a), a->type != id_ALU54B) <
               std::make_tuple(nine(b), -size(b), b->type != id_ALU54B);
    });
    int budget = 200000;
    if (!preplace_dsp_units(units, 0, bels, budget)) {
        log_info("DSP: the design needs %d of the %d DSP halves; no placement of its DSPs found up front, leaving "
                 "them to the placer\n",
                 need, have);
        return placed;
    }
    for (auto &cell : cells) {
        CellInfo *ci = cell.second.get();
        if (ci->bel == BelId() || !ci->type.in(id_MULT18X18D, id_ALU54B, id_PRADD18A, id_MULT9X9D, id_ALU24B, id_PRADD9A))
            continue;
        placed.push_back(ci);
    }
    for (CellInfo *ci : placed) {
        ci->attrs[id_BEL] = std::string(nameOfBel(ci->bel));
        unbindBel(ci->bel);
    }
    log_info("DSP: the design needs %d of the %d DSP halves; placed its %d DSP cells up front\n", need, have,
             int(placed.size()));
    return placed;
}

bool Arch::is_dsp_cib_valid(CellInfo *cell) const
{
    Loc loc = cell->getLocation();
    int block_x = loc.x - (loc.z & 7);
    dict<WireId, const NetInfo *> source;
    for (Loc dsp_loc : dsp_block_bels(block_x, loc.y)) {
        BelId bel = getBelByLocation(dsp_loc);
        CellInfo *other = getBoundBelCell(bel);
        if (other == nullptr)
            continue;
        for (auto &port : other->ports) {
            if (port.second.type != PORT_IN || port.second.net == nullptr)
                continue;
            const std::string &name = port.first.str(this);
            if (name.rfind("CLK", 0) == 0 || name.rfind("CE", 0) == 0 || name.rfind("RST", 0) == 0)
                continue;
            WireId wire = getBelPinWire(bel, port.first);
            if (wire == WireId())
                continue;
            WireId src;
            int n = 0;
            for (PipId pip : getPipsUphill(wire)) {
                src = getPipSrcWire(pip);
                if (++n > 1)
                    break;
            }
            if (n != 1)
                continue;
            auto found = source.find(src);
            if (found == source.end())
                source[src] = port.second.net;
            else if (found->second != port.second.net)
                return false;
        }
    }
    return true;
}

bool Arch::is_dsp_half_mode_valid(CellInfo *cell) const
{
    Loc loc = cell->getLocation();
    int block_x = loc.x - (loc.z & 7);
    bool nine = cell->type.in(id_MULT9X9D, id_ALU24B, id_PRADD9A);
    for (Loc dsp_loc : dsp_block_bels(block_x, loc.y)) {
        if ((dsp_loc.z & 4) != (loc.z & 4))
            continue;
        CellInfo *other = getBoundBelCell(getBelByLocation(dsp_loc));
        if (other != nullptr && other->type.in(id_MULT9X9D, id_ALU24B, id_PRADD9A) != nine)
            return false;
    }
    return true;
}

bool Arch::is_dsp9_pair_valid(CellInfo *cell) const
{
    Loc loc = cell->getLocation();
    Loc ploc = loc;
    if (cell->type == id_ALU24B)
        ploc = loc.z >= 24 ? Loc(loc.x - 1, loc.y, loc.z - 9) : Loc(loc.x + 1, loc.y, loc.z + 9);
    else
        ploc.z ^= 8;
    BelId pbel = getBelByLocation(ploc);
    CellInfo *other = pbel != BelId() ? getBoundBelCell(pbel) : nullptr;
    if (other == nullptr || other->type != cell->type)
        return true;
    auto net = [&](const CellInfo *c, IdString port) { return c->getPort(port); };
    auto same_net = [&](IdString port) {
        if (net(cell, port) != net(other, port))
            return false;
        IdString mux = getCtx()->id(port.str(getCtx()) + "MUX");
        return net(cell, port) != nullptr ||
               str_or_default(cell->params, mux, "") == str_or_default(other->params, mux, "");
    };
    auto reg_net = [&](const CellInfo *c, const std::string &reg, const char *sig, const char *def) -> const NetInfo * {
        std::string sel = str_or_default(c->params, getCtx()->id("REG_" + reg + "_" + sig), def);
        return sel == "NONE" ? nullptr : c->getPort(getCtx()->id(sel));
    };
    auto same_reg = [&](const std::string &reg) {
        bool ca = str_or_default(cell->params, getCtx()->id("REG_" + reg + "_CLK"), "NONE") != "NONE";
        bool cb = str_or_default(other->params, getCtx()->id("REG_" + reg + "_CLK"), "NONE") != "NONE";
        if (ca != cb)
            return false;
        return !ca || (reg_net(cell, reg, "CLK", "NONE") == reg_net(other, reg, "CLK", "NONE") &&
                       reg_net(cell, reg, "CE", "CE0") == reg_net(other, reg, "CE", "CE0") &&
                       reg_net(cell, reg, "RST", "RST0") == reg_net(other, reg, "RST", "RST0"));
    };
    auto same_param = [&](IdString param, const char *def) {
        return str_or_default(cell->params, param, def) == str_or_default(other->params, param, def);
    };
    if (cell->type == id_MULT9X9D)
        return same_net(id_SIGNEDA) && same_net(id_SIGNEDB) && same_net(id_SOURCEA) && same_net(id_SOURCEB) &&
               same_param(id_SOURCEB_MODE, "B_SHIFT") && same_param(id_RESETMODE, "SYNC") && same_reg("INPUTA") &&
               same_reg("INPUTB") && same_reg("PIPELINE");
    auto uses = [&](const CellInfo *c, const char *bus) {
        for (int i = 0; i < 24; i++) {
            const NetInfo *n = c->getPort(getCtx()->idf("%s%d", bus, i));
            if (n == nullptr)
                continue;
            if (bus[0] != 'R')
                return true;
            for (auto &usr : n->users)
                if (usr.port.str(getCtx()).compare(0, 3, "CFB") != 0 &&
                    usr.port.str(getCtx()).compare(0, 3, "CIN") != 0)
                    return true;
        }
        return false;
    };
    auto same_cfb = [&]() {
        bool ca = str_or_default(cell->params, id_REG_INPUTCFB_CLK, "NONE") != "NONE";
        bool cb = str_or_default(other->params, id_REG_INPUTCFB_CLK, "NONE") != "NONE";
        return !ca || !cb ||
               (reg_net(cell, "INPUTCFB", "CLK", "NONE") == reg_net(other, "INPUTCFB", "CLK", "NONE") &&
                reg_net(cell, "INPUTCFB", "CE", "CE0") == reg_net(other, "INPUTCFB", "CE", "CE0") &&
                reg_net(cell, "INPUTCFB", "RST", "RST0") == reg_net(other, "INPUTCFB", "RST", "RST0"));
    };
    if (cell->type == id_ALU24B)
        return same_net(id_OPADDNSUB) && same_param(id_OPCINSEL, "0") && same_reg("OUTPUT") && same_reg("OPCODE_0") &&
               same_reg("OPCODE_1") && same_cfb() && !(uses(cell, "CO") && uses(other, "R")) &&
               !(uses(cell, "R") && uses(other, "CO"));
    return same_net(id_SOURCEA) && same_net(id_OPPRE);
}

// Check if this DSP cell placement would result in more than four distinct
// CLK/CE/RST signals per block of two DSP slices.
bool Arch::is_dsp_location_valid(CellInfo *cell) const
{
    // Find the location of the DSP0 tile.
    int block_x = cell->getLocation().x - (cell->getLocation().z & 7);
    int block_y = cell->getLocation().y;

    const std::array<std::array<IdString, 4>, 3> block_ports = {{{id_CLK0, id_CLK1, id_CLK2, id_CLK3},
                                                                 {id_CE0, id_CE1, id_CE2, id_CE3},
                                                                 {id_RST0, id_RST1, id_RST2, id_RST3}}};
    const std::array<const char *, 3> port_names = {"CLK", "CE", "RST"};
    std::array<std::set<NetInfo *>, 3> block_nets = {};
    bool cells_locked = true;

    // Count the number of distinct CLK, CE, and RST signals used by
    for (Loc dsp_loc : dsp_block_bels(block_x, block_y)) {
        BelId dsp_bel = getBelByLocation(dsp_loc);
        CellInfo *dsp_cell = getBoundBelCell(dsp_bel);
        if (dsp_cell == nullptr)
            continue;

        if (dsp_cell->belStrength < STRENGTH_LOCKED)
            cells_locked = false;

        for (size_t i = 0; i < block_ports.size(); i++) {
            auto nets = &block_nets[i];
            for (IdString port : block_ports[i]) {
                NetInfo *net = dsp_cell->ports.at(port).net;
                if (net == nullptr)
                    continue;
                nets->insert(net);
                if (nets->size() > 4) {
                    // When all cells considered so far are locked or manually
                    // placed, the placer cannot fix this problem, so report
                    // a specific error message.
                    if (cells_locked) {
                        log_error("DSP block containing %s '%s' has more than "
                                  "four distinct %s signals.\n",
                                  dsp_cell->type.c_str(getCtx()), dsp_cell->name.c_str(getCtx()), port_names[i]);
                    }
                    return false;
                }
            }
        }
    }
    return true;
}

// Check all cells in the design to locate used DSP blocks, then remap
// CLK, CE, and RST port and attribute assignments to ensure each port
// is connected to the same net throughout each block.
void Arch::remap_dsp_blocks()
{
    std::set<Location> processed_blocks;

    const std::array<std::array<IdString, 4>, 3> block_ports = {{
            {id_CLK0, id_CLK1, id_CLK2, id_CLK3},
            {id_CE0, id_CE1, id_CE2, id_CE3},
            {id_RST0, id_RST1, id_RST2, id_RST3},
    }};

    for (auto &cell : cells) {
        CellInfo *ci = cell.second.get();
        if (!ci->type.in(id_MULT18X18D, id_ALU54B, id_PRADD18A, id_MULT9X9D, id_ALU24B, id_PRADD9A))
            continue;

        // Locate DSP0 tile for block containing this cell.
        Loc loc = ci->getLocation();
        Location block_loc(loc.x - (loc.z & 7), loc.y);
        if (processed_blocks.count(block_loc) == 1)
            continue;
        processed_blocks.insert(block_loc);

        for (auto &ports : block_ports) {
            // Store assigned nets for each port.
            std::array<NetInfo *, 4> assigned_nets = {};

            for (Loc dsp_loc : dsp_block_bels(block_loc.x, block_loc.y)) {
                BelId dsp_bel = getBelByLocation(dsp_loc);
                CellInfo *dsp_cell = getBoundBelCell(dsp_bel);
                if (dsp_cell == nullptr)
                    continue;
                remap_dsp_cell(dsp_cell, ports, assigned_nets);
            }
        }
    }
}

// Remap CLK/CE/RST ports in a DSP cell so that:
// * if a port's slot in assigned_nets already matches its net, no action
//   is taken.
// * if a port's slot in assigned_nets is empty and that port's net isn't in
//   assigned_nets, the slot is set to that port's current net and no remapping
//   is performed.
// * if a port's currently connected net is already present in a different slot
//   to that port, then remap references to that port to the already assigned
//   port instead.
// * if a port's slot in assigned_nets refers to a different net than the one
//   the port is currently connected to, and the currently connected net isn't
//   present elsewhere in assigned_nets, then allocate a new port for this net
//   and remap references to the old port to refer to the new port.
// This method is called with the same assigned_nets array for each cell
// inside a single DSP block. The end result is to ensure that for all cells
// in a single DSP block, all CLK/CE/RST ports are connected to the same net.
//
// ports: array of port names to remap, either CLK0-3 or CE0-3 or RST0-3
// assigned_nets: array of final net assignments to those four ports for
//                the block this cell is in.
void Arch::remap_dsp_cell(CellInfo *ci, const std::array<IdString, 4> &ports, std::array<NetInfo *, 4> &assigned_nets)
{
    // New names to use in attributes that used to refer to an old port name.
    std::array<IdString, 4> remap_ports = {};

    // Parameters that might need updating when ports are remapped.
    const std::array<IdString, 57> remap_params = {
            id_REG_INPUTA_CLK,      id_REG_INPUTA_CE,       id_REG_INPUTA_RST,     id_REG_INPUTB_CLK,
            id_REG_INPUTB_CE,       id_REG_INPUTB_RST,      id_REG_INPUTC_CLK,     id_REG_INPUTC_CE,
            id_REG_INPUTC_RST,      id_REG_PIPELINE_CLK,    id_REG_PIPELINE_CE,    id_REG_PIPELINE_RST,
            id_REG_OUTPUT_CLK,      id_REG_OUTPUT_CE,       id_REG_OUTPUT_RST,     id_REG_INPUTC0_CLK,
            id_REG_INPUTC0_CE,      id_REG_INPUTC0_RST,     id_REG_INPUTC1_CLK,    id_REG_INPUTC1_CE,
            id_REG_INPUTC1_RST,     id_REG_OPCODEOP0_0_CLK, id_REG_OPCODEOP0_0_CE, id_REG_OPCODEOP0_0_RST,
            id_REG_OPCODEOP1_0_CLK, id_REG_OPCODEOP0_1_CLK, id_REG_OPCODEOP0_1_CE, id_REG_OPCODEOP0_1_RST,
            id_REG_OPCODEOP1_1_CLK, id_REG_OPCODEIN_0_CLK,  id_REG_OPCODEIN_0_CE,  id_REG_OPCODEIN_0_RST,
            id_REG_OPCODEIN_1_CLK,  id_REG_OPCODEIN_1_CE,   id_REG_OPCODEIN_1_RST, id_REG_OUTPUT0_CLK,
            id_REG_OUTPUT0_CE,      id_REG_OUTPUT0_RST,     id_REG_OUTPUT1_CLK,    id_REG_OUTPUT1_CE,
            id_REG_OUTPUT1_RST,     id_REG_FLAG_CLK,        id_REG_FLAG_CE,        id_REG_FLAG_RST,
            id_REG_INPUTCFB_CLK,    id_REG_INPUTCFB_CE,     id_REG_INPUTCFB_RST,   id_HIGHSPEED_CLK,
            id_REG_OPPRE_CLK,       id_REG_OPPRE_CE,        id_REG_OPPRE_RST,
            getCtx()->id("REG_OPCODE_0_CLK"), getCtx()->id("REG_OPCODE_0_CE"), getCtx()->id("REG_OPCODE_0_RST"),
            getCtx()->id("REG_OPCODE_1_CLK"), getCtx()->id("REG_OPCODE_1_CE"), getCtx()->id("REG_OPCODE_1_RST"),
    };

    // First, go through each port and determine which new port to assign
    // its net to, and what to remap any parmeters that reference it.
    for (size_t i = 0; i < ports.size(); i++) {
        IdString port = ports[i];
        NetInfo *net = ci->ports.at(port).net;
        if (net == nullptr)
            continue;
        auto assigned = std::find(assigned_nets.cbegin(), assigned_nets.cend(), net);
        if (assigned == assigned_nets.cend()) {
            if (assigned_nets[i] == nullptr) {
                // If neither the net nor the port have been assigned
                // yet, we can simply assign the net to its original
                // port and don't need to change any params.
                assigned_nets[i] = net;
            } else {
                // If the net hasn't been assigned but the port has,
                // we need to assign the net to a different port and
                // update any attributes that refer to it, while
                // ensuring the net at the new port is preserved.
                size_t j = std::distance(assigned_nets.cbegin(),
                                         std::find(assigned_nets.cbegin(), assigned_nets.cend(), nullptr));
                if (j == assigned_nets.size()) {
                    log_error("DSP block containing %s '%s': no unused ports "
                              "to remap %s to; too many distinct signals in "
                              "block.\n",
                              ci->type.c_str(getCtx()), ci->name.c_str(getCtx()), port.c_str(getCtx()));
                }
                assigned_nets[j] = net;
                remap_ports[i] = ports[j];
                log_info("DSP: %s '%s': Connection to %s remapped to %s\n", ci->type.c_str(getCtx()),
                         ci->name.c_str(getCtx()), ports[i].c_str(getCtx()), ports[j].c_str(getCtx()));
            }
        } else if (*assigned != assigned_nets[i]) {
            // If the net has been assigned already and to a different
            // port than this one, we'll remap the port and attributes
            // to point to the already-assigned port.
            size_t j = std::distance(assigned_nets.cbegin(), assigned);
            remap_ports[i] = ports[j];
            log_info("DSP: %s '%s': Connection to %s remapped to %s\n", ci->type.c_str(getCtx()),
                     ci->name.c_str(getCtx()), ports[i].c_str(getCtx()), ports[j].c_str(getCtx()));
        }
    }

    // Second, connect each port to its assigned net.
    for (size_t i = 0; i < ports.size(); i++) {
        IdString port = ports[i];
        ci->disconnectPort(port);
        if (assigned_nets[i] != nullptr) {
            ci->connectPort(port, assigned_nets[i]);
        }
    }

    // Third, remap any parameters that refer to old ports to refer to the
    // new port instead.
    for (auto remap_param : remap_params) {
        auto param = ci->params.find(remap_param);
        if (param == ci->params.end())
            continue;
        for (size_t i = 0; i < remap_ports.size(); i++) {
            Property &prop = param->second;
            if (remap_ports[i] != IdString() && prop.is_string && prop.str == ports[i].str(getCtx())) {
                prop = Property(remap_ports[i].str(getCtx()));
                break;
            }
        }
    }

    // Finally, only when remapping CLK ports, also move any `CLKn_DIV`
    // to the new clock port.
    const std::array<IdString, 4> clk_div_params = {id_CLK0_DIV, id_CLK1_DIV, id_CLK2_DIV, id_CLK3_DIV};
    std::array<Property, 4> new_clk_div_props = {};
    if (ports[0] == id_CLK0) {
        for (size_t i = 0; i < 4; i++) {
            auto param = ci->params.find(clk_div_params[i]);
            if (remap_ports[i] == IdString() && param != ci->params.end())
                new_clk_div_props[i] = param->second;
        }
        for (size_t i = 0; i < 4; i++) {
            if (remap_ports[i] == IdString())
                continue;
            auto param = ci->params.find(clk_div_params[i]);
            if (param == ci->params.end())
                continue;
            size_t j = std::distance(ports.cbegin(), std::find(ports.cbegin(), ports.cend(), remap_ports[i]));
            if (j != ports.size() && new_clk_div_props[j] == Property()) {
                new_clk_div_props[j] = param->second;
            }
        }

        for (size_t i = 0; i < 4; i++) {
            if (new_clk_div_props[i] != Property()) {
                ci->params[clk_div_params[i]] = new_clk_div_props[i];
            } else {
                ci->params.erase(clk_div_params[i]);
            }
        }
    }
}

void Arch::setup_wire_locations()
{
    wire_loc_overrides.clear();
    for (auto &cell : cells) {
        CellInfo *ci = cell.second.get();
        if (ci->bel == BelId())
            continue;
        if (ci->type.in(id_ALU54B, id_MULT18X18D, id_PRADD18A, id_MULT9X9D, id_ALU24B, id_PRADD9A, id_DCUA, id_DDRDLL, id_DQSBUFM, id_EHXPLLL)) {
            for (auto &port : ci->ports) {
                if (port.second.net == nullptr)
                    continue;
                WireId pw = getBelPinWire(ci->bel, port.first);
                if (pw == WireId())
                    continue;
                if (port.second.type == PORT_OUT) {
                    for (auto dh : getPipsDownhill(pw)) {
                        WireId pip_dst = getPipDstWire(dh);
                        wire_loc_overrides[pw] = std::make_pair(pip_dst.location.x, pip_dst.location.y);
                        break;
                    }
                } else {
                    for (auto uh : getPipsUphill(pw)) {
                        WireId pip_src = getPipSrcWire(uh);
                        wire_loc_overrides[pw] = std::make_pair(pip_src.location.x, pip_src.location.y);
                        break;
                    }
                }
            }
        }
    }
}

NEXTPNR_NAMESPACE_END
