import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Homotopy.Contractible

open Set Topology
open scoped ContinuousMap

universe u v w

/-- The union of the coordinate simplices of the nonempty independent faces. -/
abbrev CarneroBravoQuestion22.IndependenceSpace {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) :=
  {x : V → ℝ // ∃ s : Finset V, (s.Nonempty ∧ G.IsIndepSet (s : Set V)) ∧
    x ∈ convexHull ℝ ((fun a : V => Pi.single a (1 : ℝ)) '' (s : Set V))}

/-- The unit sphere of dimension `d`, with its Euclidean subspace topology. -/
abbrev CarneroBravoQuestion22.Sphere (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

def CarneroBravoQuestion22.collapseSetoid {X : Type u} (C : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ C ∧ y ∈ C)
  iseqv := ⟨fun _ => Or.inl rfl,
    by
      rintro x y (h | ⟨hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy, hx⟩,
    by
      rintro x y z (rfl | ⟨hx, hy⟩) hz
      · exact hz
      · rcases hz with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩⟩

/-- Identify all the chosen basepoints with a single distinguished point. -/
abbrev CarneroBravoQuestion22.Wedge {J : Type u} {Z : J → Type v} (b : ∀ j, Z j) :=
  Quotient (CarneroBravoQuestion22.collapseSetoid
    ({x | x = Sum.inl () ∨ ∃ j, x = Sum.inr ⟨j, b j⟩} : Set (Unit ⊕ (Σ j, Z j))))

def CarneroBravoQuestion22.SP (X : Type u) [TopologicalSpace X] : Prop :=
  ContractibleSpace X ∨ ∃ (J : Type v) (d : J → ℕ)
    (q : ∀ j, CarneroBravoQuestion22.Sphere (d j)),
    Nonempty (X ≃ₕ CarneroBravoQuestion22.Wedge q)

def CarneroBravoQuestion22.P (X : Type u) [TopologicalSpace X] : Prop :=
  CarneroBravoQuestion22.SP.{u, w} X ∨ ∃ (A : Type v) (J : A → Type w)
    (d : ∀ a, J a → ℕ) (q : ∀ a j, CarneroBravoQuestion22.Sphere (d a j)),
    Nonempty (X ≃ₕ (Σ a : A, CarneroBravoQuestion22.Wedge (q a)))

def CarneroBravoQuestion22.SW {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty →
    CarneroBravoQuestion22.SP.{u, v} (CarneroBravoQuestion22.IndependenceSpace (G.induce S))

def CarneroBravoQuestion22.W {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∀ S : Set V,
    CarneroBravoQuestion22.P.{u, v, w} (CarneroBravoQuestion22.IndependenceSpace (G.induce S))

def CarneroBravoQuestion22.lexicographicProduct {V U : Type u}
    (G : SimpleGraph V) (H : SimpleGraph U) : SimpleGraph (V × U) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
    (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x.1) (fun h => H.loopless.irrefl x.2 h.2)⟩

/-- Carnero Bravo, arXiv:2505.06457v2, Question 22. -/
def wishpool_target_prop : Prop :=
  ∀ {V U : Type u} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SimpleGraph V) (H : SimpleGraph U),
    2 ≤ Fintype.card V → 2 ≤ Fintype.card U →
    CarneroBravoQuestion22.SW.{u, v} G → CarneroBravoQuestion22.SW.{u, w} H →
    CarneroBravoQuestion22.W.{u, 0, 0} (CarneroBravoQuestion22.lexicographicProduct G H)
