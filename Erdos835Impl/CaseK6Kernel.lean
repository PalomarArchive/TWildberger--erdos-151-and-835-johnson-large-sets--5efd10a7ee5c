/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

/-!
# Pure-Kernel Fin-6 Combinatorial Certificates (`Erdos835Impl/CaseK6Kernel.lean`)

Contains the self-contained `Fin 6` finite boolean definitions and pure-kernel (`by decide`,
`0 native_decide`, `0 sorry`) certificates used by `Erdos835Impl/CaseK6.lean`.
-/

@[expose] public section

namespace Erdos835Impl.K6

/-- Left endpoint of each of the 15 unordered pairs of `Fin 6`. -/
def edgeU : Fin 15 → Fin 6
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 2 | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 2
  | ⟨12, _⟩ => 3 | ⟨13, _⟩ => 3
  | ⟨14, _⟩ => 4

/-- Right endpoint of each of the 15 unordered pairs of `Fin 6`. -/
def edgeV : Fin 15 → Fin 6
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 5
  | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 4 | ⟨11, _⟩ => 5
  | ⟨12, _⟩ => 4 | ⟨13, _⟩ => 5
  | ⟨14, _⟩ => 5

/-- Symmetric lookup mapping `u ≠ v : Fin 6` to its edge index `Fin 15` (returns `0` on `u = v`). -/
def pairIdx (u v : Fin 6) : Fin 15 :=
  let a := min u v
  let b := max u v
  if a = 0 then
    if b = 1 then 0 else if b = 2 then 1 else if b = 3 then 2 else if b = 4 then 3 else 4
  else if a = 1 then
    if b = 2 then 5 else if b = 3 then 6 else if b = 4 then 7 else 8
  else if a = 2 then
    if b = 3 then 9 else if b = 4 then 10 else 11
  else if a = 3 then
    if b = 4 then 12 else 13
  else 14

/-- Whether two edge indices `< 15` share exactly one endpoint in `Fin 6`. -/
def shareOne (i j : Fin 15) : Bool :=
  (i != j) &&
  (edgeU i == edgeU j || edgeU i == edgeV j || edgeV i == edgeU j || edgeV i == edgeV j)

def shareOneNat (i j : Nat) : Bool :=
  if hi : i < 15 then
    if hj : j < 15 then shareOne ⟨i, hi⟩ ⟨j, hj⟩ else false
  else false

/-- All 15 perfect matchings (1-factors) on `Fin 6` as 15-bit `Nat` masks. -/
def all1Factors : List Nat :=
  [16897, 9217, 6145, 16450, 8322, 4354, 16420, 2180, 1284, 8232, 2120, 776, 4144, 1104, 656]

/-- All 20 triangle masks (`3`-subsets of `Fin 6`) as 15-bit `Nat` masks. -/
def triMasks : List Nat :=
  [35, 69, 137, 273, 518, 1034, 2066, 4108, 8212, 16408,
   608, 1184, 2336, 4288, 8512, 16768, 5632, 10752, 19456, 28672]

/-- For each excluded pair `q : Fin 15`, the 3 perfect matchings on `Fin 6 \ {edgeU q, edgeV q}`. -/
def k4Matchings : Fin 15 → List Nat
  | ⟨0, _⟩ => [16896, 9216, 6144]
  | ⟨1, _⟩ => [16448, 8320, 4352]
  | ⟨2, _⟩ => [16416, 2176, 1280]
  | ⟨3, _⟩ => [8224, 2112, 768]
  | ⟨4, _⟩ => [4128, 1088, 640]
  | ⟨5, _⟩ => [16388, 8200, 4112]
  | ⟨6, _⟩ => [16386, 2056, 1040]
  | ⟨7, _⟩ => [8194, 2052, 528]
  | ⟨8, _⟩ => [4098, 1028, 520]
  | ⟨9, _⟩ => [16385, 264, 144]
  | ⟨10, _⟩ => [8193, 260, 80]
  | ⟨11, _⟩ => [4097, 132, 72]
  | ⟨12, _⟩ => [2049, 258, 48]
  | ⟨13, _⟩ => [1025, 130, 40]
  | ⟨14, _⟩ => [513, 66, 36]

def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

def fin15List : List (Fin 15) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

def permsWithHead (c : Fin 6) : List (List (Fin 6)) :=
  fin6List.flatMap fun x1 =>
    if x1 == c then [] else
    fin6List.flatMap fun x2 =>
      if x2 == c || x2 == x1 then [] else
      fin6List.flatMap fun x3 =>
        if x3 == c || x3 == x1 || x3 == x2 then [] else
        fin6List.flatMap fun x4 =>
          if x4 == c || x4 == x1 || x4 == x2 || x4 == x3 then [] else
          fin6List.flatMap fun x5 =>
            if x5 == c || x5 == x1 || x5 == x2 || x5 == x3 || x5 == x4 then [] else
            [[c, x1, x2, x3, x4, x5]]

def allPerms6 : List (List (Fin 6)) :=
  fin6List.flatMap permsWithHead

def bitPair (u v : Fin 6) : Nat := 1 <<< (pairIdx u v).1

def mask3 (a0 b0 a1 b1 a2 b2 : Fin 6) : Nat :=
  bitPair a0 b0 ||| bitPair a1 b1 ||| bitPair a2 b2

def mask2 (a1 b1 a2 b2 : Fin 6) : Nat :=
  bitPair a1 b1 ||| bitPair a2 b2

def triMask3 (y1 y2 y3 : Fin 6) : Nat :=
  bitPair y1 y2 ||| bitPair y1 y3 ||| bitPair y2 y3

def isEdgeOf3 (a0 b0 a1 b1 a2 b2 u v : Fin 6) : Bool :=
  (u == a0 && v == b0) || (u == b0 && v == a0) ||
  (u == a1 && v == b1) || (u == b1 && v == a1) ||
  (u == a2 && v == b2) || (u == b2 && v == a2)

def isEdgeOf2 (a1 b1 a2 b2 u v : Fin 6) : Bool :=
  (u == a1 && v == b1) || (u == b1 && v == a1) ||
  (u == a2 && v == b2) || (u == b2 && v == a2)

def isTriEdge (y1 y2 y3 u v : Fin 6) : Bool :=
  (u == y1 && v == y2) || (u == y2 && v == y1) ||
  (u == y1 && v == y3) || (u == y3 && v == y1) ||
  (u == y2 && v == y3) || (u == y3 && v == y2)

/-- Pure-kernel check that every 6-tuple of distinct vertices yields a valid `all1Factors` mask. -/
def checkMask3Spec : Bool :=
  fin6List.all fun c =>
    (permsWithHead c).all fun p =>
      match p with
      | [a0, b0, a1, b1, a2, b2] =>
        let m := mask3 a0 b0 a1 b1 a2 b2
        all1Factors.contains m && decide (m < 32768) &&
        fin15List.all fun e => (m.testBit e.1 == isEdgeOf3 a0 b0 a1 b1 a2 b2 (edgeU e) (edgeV e))
      | _ => true

theorem checkMask3Spec_eq_true : checkMask3Spec = true := by decide

/-- Pure-kernel check that every 4-vertex matching outside `{y1, y2}` yields a `k4Matchings` mask. -/
def checkMask2Spec : Bool :=
  fin6List.all fun c =>
    (permsWithHead c).all fun p =>
      match p with
      | [y1, y2, a1, b1, a2, b2] =>
        let m := mask2 a1 b1 a2 b2
        (k4Matchings (pairIdx y1 y2)).contains m && decide (m < 32768) &&
        fin15List.all fun e => (m.testBit e.1 == isEdgeOf2 a1 b1 a2 b2 (edgeU e) (edgeV e))
      | _ => true

theorem checkMask2Spec_eq_true : checkMask2Spec = true := by decide

/-- Pure-kernel check that every 3 distinct vertices yield a `triMasks` triangle mask. -/
def checkTriMask3Spec : Bool :=
  fin6List.all fun c =>
    (permsWithHead c).all fun p =>
      match p with
      | [y1, y2, y3, _, _, _] =>
        let m := triMask3 y1 y2 y3
        triMasks.contains m && decide (m < 32768) &&
        fin15List.all fun e => (m.testBit e.1 == isTriEdge y1 y2 y3 (edgeU e) (edgeV e))
      | _ => true

theorem checkTriMask3Spec_eq_true : checkTriMask3Spec = true := by decide

/-- Pure-kernel check that any 3 matchings in `all1Factors` leave at least one of the 15 edges uncovered. -/
def checkThree1FactorsLeaveFreeEdge : Bool :=
  all1Factors.all fun f0 =>
    all1Factors.all fun f1 =>
      all1Factors.all fun f2 =>
        fin15List.any fun e => !((f0 ||| f1 ||| f2).testBit e.1)

theorem checkThree1FactorsLeaveFreeEdge_eq_true :
    checkThree1FactorsLeaveFreeEdge = true := by decide

/-- Pure-kernel check of basic `edgeU`, `edgeV`, `pairIdx` roundtrip facts. -/
def checkEdgeTableSpec : Bool :=
  fin15List.all (fun e => decide (edgeU e < edgeV e) && (pairIdx (edgeU e) (edgeV e) == e) &&
    (pairIdx (edgeV e) (edgeU e) == e)) &&
  fin6List.all (fun u => fin6List.all fun v =>
    if u == v then true
    else
      let e := pairIdx u v
      (edgeU e == u && edgeV e == v) || (edgeU e == v && edgeV e == u))

theorem checkEdgeTableSpec_eq_true : checkEdgeTableSpec = true := by decide

/-- Accumulate the bitwise OR of `pre[j]` over all `j < idx` that share one endpoint with `idx`,
where `revPre` stores `[pre[idx-1], ..., pre[0]]` in reverse order. -/
def usedMaskRev (idx : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | j + 1, m :: ms =>
    let rest := usedMaskRev idx j ms
    if shareOneNat j idx then m ||| rest else rest

def getRev01 : List Nat → Nat × Nat
  | [m1, m0] => (m0, m1)
  | _ :: ms => getRev01 ms
  | [] => (0, 0)

def hasFreeTriangle (u : Nat) : Bool :=
  triMasks.any fun tm => (u &&& tm) == 0

def stepM0 (idx : Nat) (tables : List (List Nat)) : List (List Nat) :=
  tables.flatMap fun revPre =>
    let used := usedMaskRev idx idx revPre
    all1Factors.filterMap fun f =>
      let cond0 := if idx < 5 then f.testBit idx else true
      let condU := (f &&& used) == 0
      let condT :=
        if idx == 5 then
          let (m0, m1) := getRev01 revPre
          hasFreeTriangle (m0 ||| m1 ||| f)
        else true
      if cond0 && condU && condT then some (f :: revPre) else none

def buildM0Aux : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | n + 1, acc => stepM0 n (buildM0Aux n acc)

def validM0RevTables : List (List Nat) := buildM0Aux 15 [[]]

def getMaskAt (m0 : List Nat) (idx : Nat) : Nat :=
  match m0.drop idx with
  | m :: _ => m
  | [] => 0

def getFin6At (pi : List (Fin 6)) (a : Fin 6) : Fin 6 :=
  match pi.drop a.1 with
  | x :: _ => x
  | [] => 0

def stepMC (m0 : List Nat) (pi : List (Fin 6)) (idx : Nat) (mcs : List (List Nat)) :
    List (List Nat) :=
  if h : idx < 15 then
    if mcs.isEmpty then []
    else
      let e : Fin 15 := ⟨idx, h⟩
      let qi := pairIdx (getFin6At pi (edgeU e)) (getFin6At pi (edgeV e))
      let m0e := getMaskAt m0 idx
      let cands := k4Matchings qi
      mcs.flatMap fun revPre =>
        let used := m0e ||| usedMaskRev idx idx revPre
        cands.filterMap fun km =>
          if (km &&& used) == 0 then some (km :: revPre) else none
  else mcs

def buildMCAux (m0 : List Nat) (pi : List (Fin 6)) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => stepMC m0 pi n (buildMCAux m0 pi n)

def findBucket (m0 : List Nat) (c : Fin 6) : List (List (Fin 6) × List Nat) :=
  (permsWithHead c).flatMap fun pi =>
    (buildMCAux m0 pi 15).map fun revMc => (pi, revMc)

def listsDeranged : List (Fin 6) → List (Fin 6) → Bool
  | x :: xs, y :: ys => (x != y) && listsDeranged xs ys
  | _, _ => true

def masksDisjointList : List Nat → List Nat → Bool
  | x :: xs, y :: ys => ((x &&& y) == 0) && masksDisjointList xs ys
  | _, _ => true

def checkAllK6 : Bool :=
  validM0RevTables.all fun revM0 =>
    let m0 := revM0.reverse
    let b0 := findBucket m0 0
    let b1 := findBucket m0 1
    b0.all fun (pi0, mc0) =>
      b1.all fun (pi1, mc1) =>
        !(listsDeranged pi0 pi1 && masksDisjointList mc0 mc1)

theorem checkAllK6_eq_true : checkAllK6 = true := by decide

end Erdos835Impl.K6
