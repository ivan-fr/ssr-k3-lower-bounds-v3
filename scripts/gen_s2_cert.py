#!/usr/bin/env python3
"""Generate SSRK3/PureCertS2.lean: zero-Mathlib pure-Init 4D exact-Int interval
certificate proving Phi3(u, v) <= 5800 on S in [396/256, 2] with v3 = 1."""

SCALE = 256
S_LO_I = 396  # 396/256 = 1.546875
S_HI_I = 512  # 512/256 = 2.0
TARGET_I = 5800 * (SCALE ** 31)

def iv_mul(a, b):
    ps = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (min(ps), max(ps))

def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_abs(a): return max(abs(a[0]), abs(a[1]))

def check_leaf(v1, v2, u1, u2):
    if v1[0] > v2[1] or u1[0] > u2[1]:
        return True
    S = (v1[0] + v2[0] + SCALE, v1[1] + v2[1] + SCALE)
    if S[1] < S_LO_I or S[0] > S_HI_I:
        return True
    S = (max(S[0], S_LO_I), min(S[1], S_HI_I))
    u3 = (S[0] - u1[1] - u2[1], S[1] - u1[0] - u2[0])
    if u3[1] < u2[0] or u3[0] > SCALE or u3[1] < 0:
        return True
    u3 = (max(u3[0], u2[0], 0), min(u3[1], SCALE))
    us = [u1, u2, u3]
    vs = [v1, v2, (SCALE, SCALE)]
    ts = [iv_mul(x, iv_sub(S, x)) for x in us]
    rs = [iv_mul(x, iv_sub(S, x)) for x in vs]
    M = (S[1] * S[1]) // 4 + 1
    ts = [(max(0, a), min(M, b)) for a, b in ts]
    rs = [(max(0, a), min(M, b)) for a, b in rs]
    ub = (1 << 31) * S[1]
    for a, b in ts:
        ub *= b
    for a, b in rs:
        ub *= b
    for i in range(3):
        for j in range(3):
            d1 = iv_abs(iv_sub(ts[i], rs[j]))
            d2 = iv_abs(iv_sub(us[i], vs[j])) * iv_abs(iv_sub(S, iv_add(us[i], vs[j])))
            ub *= min(d1, d2)
    return ub <= TARGET_I

def build_tree(v1, v2, u1, u2):
    if check_leaf(v1, v2, u1, u2):
        return ("L",)
    widths = [v1[1]-v1[0], v2[1]-v2[0], u1[1]-u1[0], u2[1]-u2[0]]
    idx = widths.index(max(widths))
    boxes = [v1, v2, u1, u2]
    lo, hi = boxes[idx]
    assert hi - lo > 1, f"Failed at unit box {boxes}"
    mid = (lo + hi) // 2
    b1 = list(boxes); b1[idx] = (lo, mid)
    b2 = list(boxes); b2[idx] = (mid, hi)
    return ("S", idx, mid, build_tree(*b1), build_tree(*b2))

def count_leaves(t):
    return 1 if t[0] == "L" else count_leaves(t[3]) + count_leaves(t[4])

def fmt_tree(t, indent=2):
    if t[0] == "L":
        return ".leaf"
    _, idx, mid, l, r = t
    ctor = [".splitV1", ".splitV2", ".splitU1", ".splitU2"][idx]
    if l[0] == "L" and r[0] == "L":
        return f"({ctor} {mid} .leaf .leaf)"
    return f"({ctor} {mid} {fmt_tree(l, indent+2)} {fmt_tree(r, indent+2)})"

root = ((0, 128), (64, 256), (0, 176), (0, 256))
tree = build_tree(*root)
n_leaves = count_leaves(tree)
print(f"Built exact integer 4D tree: {n_leaves} leaves")

lean_code = f"""/-
Pure Lean `Init` (ZERO Mathlib) exact-integer 4D interval verifier for
Phi3(u, v) <= 5800 on S in [396/256, 2] with v3 = 1.
Total leaves: {n_leaves}. Verified via `by decide +kernel` (zero native_decide).
-/

namespace SSRK3.PureCertS2

def scale : Int := 256
def sLo : Int := 396
def sHi : Int := 512
def targetI : Int := 5800 * (256 ^ 31)

abbrev Iv := Int × Int

def ivAdd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)

def ivMul (a b : Iv) : Iv :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

def ivAbsMax (a : Iv) : Int :=
  max (Int.ofNat a.1.natAbs) (Int.ofNat a.2.natAbs)

def checkLeaf (v1 v2 u1 u2 : Iv) : Bool :=
  if v1.1 > v2.2 || u1.1 > u2.2 then true
  else
    let s1 := v1.1 + v2.1 + scale
    let s2 := v1.2 + v2.2 + scale
    if s2 < sLo || s1 > sHi then true
    else
      let S : Iv := (max s1 sLo, min s2 sHi)
      let u3Lo := S.1 - u1.2 - u2.2
      let u3Hi := S.2 - u1.1 - u2.1
      if u3Hi < u2.1 || u3Lo > scale || u3Hi < 0 then true
      else
        let u3 : Iv := (max (max u3Lo u2.1) 0, min u3Hi scale)
        let v3 : Iv := (scale, scale)
        let M : Int := (S.2 * S.2) / 4 + 1
        let mkT (x : Iv) : Iv :=
          let p := ivMul x (ivSub S x)
          (max 0 p.1, min M p.2)
        let t1 := mkT u1; let t2 := mkT u2; let t3 := mkT u3
        let r1 := mkT v1; let r2 := mkT v2; let r3 := mkT v3
        let pairUb (ui vj ti rj : Iv) : Int :=
          let d1 := ivAbsMax (ivSub ti rj)
          let d2 := ivAbsMax (ivSub ui vj) * ivAbsMax (ivSub S (ivAdd ui vj))
          min d1 d2
        let p11 := pairUb u1 v1 t1 r1
        let p12 := pairUb u1 v2 t1 r2
        let p13 := pairUb u1 v3 t1 r3
        let p21 := pairUb u2 v1 t2 r1
        let p22 := pairUb u2 v2 t2 r2
        let p23 := pairUb u2 v3 t2 r3
        let p31 := pairUb u3 v1 t3 r1
        let p32 := pairUb u3 v2 t3 r2
        let p33 := pairUb u3 v3 t3 r3
        let ub : Int :=
          (2 ^ 31 : Int) * S.2 *
          (t1.2 * t2.2 * t3.2) * (r1.2 * r2.2 * r3.2) *
          (p11 * p12 * p13) * (p21 * p22 * p23) * (p31 * p32 * p33)
        decide (ub ≤ targetI)

inductive Tree where
  | leaf : Tree
  | splitV1 : Int → Tree → Tree → Tree
  | splitV2 : Int → Tree → Tree → Tree
  | splitU1 : Int → Tree → Tree → Tree
  | splitU2 : Int → Tree → Tree → Tree

def checkTree (v1 v2 u1 u2 : Iv) : Tree → Bool
  | .leaf => checkLeaf v1 v2 u1 u2
  | .splitV1 m l r => checkTree (v1.1, m) v2 u1 u2 l && checkTree (m, v1.2) v2 u1 u2 r
  | .splitV2 m l r => checkTree v1 (v2.1, m) u1 u2 l && checkTree v1 (m, v2.2) u1 u2 r
  | .splitU1 m l r => checkTree v1 v2 (u1.1, m) u2 l && checkTree v1 v2 (m, u1.2) u2 r
  | .splitU2 m l r => checkTree v1 v2 u1 (u2.1, m) l && checkTree v1 v2 u1 (m, u2.2) r

def certTree : Tree :=
  {fmt_tree(tree)}

theorem s2_cert_ok : checkTree (0, 128) (64, 256) (0, 176) (0, 256) certTree = true := by
  decide +kernel

end SSRK3.PureCertS2
"""

out_path = "/Users/ivanbesevic/Documents/work/ssr-k3-lower-bounds/lean/SSRK3/PureCertS2.lean"
with open(out_path, "w") as f:
    f.write(lean_code)
print(f"Wrote {out_path} ({len(lean_code)} bytes)")
