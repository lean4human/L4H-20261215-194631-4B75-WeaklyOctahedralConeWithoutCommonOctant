import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Data.Set.Card

def sameOctant56328 (S : Set (Projectivization ℝ (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ∀ p ∈ S,
    (∀ i, 0 ≤ inner ℝ (b i) p.rep) ∨ (∀ i, inner ℝ (b i) p.rep ≤ 0)

def weakOctant56328 (S : Set (Projectivization ℝ (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  ∀ T ⊆ S, T.ncard = 3 → sameOctant56328 T

def coneLines56328 (x : EuclideanSpace ℝ (Fin 3)) :
    Set (Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {p | ‖x‖ ^ 2 * ‖p.rep‖ ^ 2 < 2 * (inner ℝ x p.rep) ^ 2}

def wishpool_target_prop : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
    weakOctant56328 (coneLines56328 x) ∧ ¬ sameOctant56328 (coneLines56328 x)
