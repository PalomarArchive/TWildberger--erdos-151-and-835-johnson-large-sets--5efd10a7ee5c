/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Lattice.Nat
import Erdos151Theory
import Erdos835Impl

/-!
# Erdős Problems #151 and #835: Clique Transversals, Complement-Invariant Johnson Large Sets, and Chromatic Lower Bounds (`Solution.lean`)
-/

@[expose] public section

/-- Stock-Mathlib match of `FormalConjecturesForMathlib.Data.Nat.Prime.Composite`:
a natural number `n` is composite iff `1 < n ∧ ¬n.Prime`. -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace SimpleGraph

/-- `s` is a maximal clique of `G` with at least two vertices
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`). -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

/-- The Johnson graph $J(n, k)$ has as vertices the $k$-subsets of `Fin n`, with two vertices
adjacent iff their intersection has size $k - 1$
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/GraphConstructors.lean`). -/
@[simps -isSimp]
def johnson (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // Finset.card s = k} where
  Adj s t := Finset.card (s.val ∩ t.val) + 1 = k
  symm.symm s t h := by simpa [Finset.inter_comm]
  loopless.irrefl := by simp +contextual

scoped notation "J(" n ", " k ")" => johnson n k

end SimpleGraph

namespace Erdos151

open SimpleGraph

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices (`FormalConjectures/ErdosProblems/151.lean`). -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

/-- If $G$ is triangle-free, then $\tau(G)\leq n-H(n)$
(`FormalConjectures/ErdosProblems/151.lean`). -/
theorem erdos_151.variants.cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n := by
  exact Erdos151Theory.cliqueFree_three_bound n G hG

/-- For every graph $G$ on $n$ vertices, $\tau(G)\leq n-\lfloor\sqrt{n}\rfloor$
(`FormalConjectures/ErdosProblems/151.lean`). -/
theorem erdos_151.variants.sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  exact Erdos151Theory.sqrt_bound n G

/-- Erdős–Gallai–Tuza triangular-number clique-transversal bound `[EGT92]`: whenever
$k(k + 1) \le 2n$, every graph $G$ on $n$ vertices satisfies $\tau(G) \le n - k$. -/
theorem erdos_151_erdos_gallai_tuza_triangular (n k : ℕ) (G : SimpleGraph (Fin n))
    (hk : k * (k + 1) ≤ 2 * n) : cliqueTransversalNumber G ≤ n - k := by
  exact Erdos151Theory.erdos_gallai_tuza_triangular n k G hk

/-- Exact sharpness on triangle-free graphs: for every $n \in \mathbb{N}$, some triangle-free
graph $G$ on $n$ vertices achieves $\tau(G) = n - H(n)$. -/
theorem erdos_151_sharp_cliqueFree_three (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ cliqueTransversalNumber G = n - H n := by
  exact Erdos151Theory.sharp_cliqueFree_three n

/-- Unconditional verification of `Erdos151.erdos_151` across all $n \le 8$ and $10 \le n \le 13$. -/
theorem erdos_151_small_regimes (n : ℕ) (hn : n ≤ 8 ∨ (10 ≤ n ∧ n ≤ 13))
    (G : SimpleGraph (Fin n)) : cliqueTransversalNumber G ≤ n - H n := by
  exact Erdos151Theory.small_regimes_bound n hn G

end Erdos151

namespace Erdos835

open Finset SimpleGraph
open scoped Nat

/-- For $3 \le k \le 8$, the chromatic number of $J(2k, k)$ is strictly greater than $k + 1$
(`FormalConjectures/ErdosProblems/835.lean`). -/
theorem johnsonGraph_2k_k_chromaticNumber_known_cases (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) :
    J(2 * k, k).chromaticNumber > k + 1 := by
  exact Erdos835Impl.johnsonGraph_2k_k_chromaticNumber_known_cases k hk hk'

/-- Implicit-`k` formulation in `FormalConjectures/ErdosProblems/835.lean`: for $3 \le k \le 8$,
$k + 1 < \chi(J(2k, k))$. -/
theorem chromaticNumber_johnson_2k_k_lower_bound {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 8) :
    (k + 1 : ℕ∞) < J(2 * k, k).chromaticNumber := by
  exact Erdos835Impl.chromaticNumber_johnson_2k_k_lower_bound hk hk'

/-- Ma and Tang's composite-order obstruction (`FormalConjectures/ErdosProblems/835.lean`),
proved here via `0 decide` integer inclusion-exclusion and falling-factorial divisibility. -/
theorem johnson_chromaticNumber_composite (k : ℕ) (hk : 2 < k) (h : (k + 1).Composite) :
    (k + 1 : ℕ∞) < J(2 * k, k).chromaticNumber := by
  exact Erdos835Impl.johnson_chromaticNumber_composite k hk h

/-- Odd-`k` obstruction (`FormalConjectures/ErdosProblems/835.lean`), proved in one step from the
universal complement-invariance equation $(k + 1) x_0 = k(-1)^k + 1$ (`0 decide`). -/
theorem johnson_chromaticNumber_odd (k : ℕ) (hk : 2 < k) (h : Odd k) :
    (k + 1 : ℕ∞) < J(2 * k, k).chromaticNumber := by
  exact Erdos835Impl.johnson_chromaticNumber_odd k hk h

end Erdos835
