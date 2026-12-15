/- Reading edition
Defines the first-coordinate weight vector and the sets of Witt multi-indices of exact total
weight e, and of those whose first-coordinate weight is below nu. It states two hypotheses: an
injective weight-preserving automorphism that carries vanishing at the zeroth Witt variable to
vanishing at a primitive linear form, and a counting inequality bounding d times the number of
low indices below the number of all exact-weight indices.
-/

import P.Roth.E.EffectiveRothParameterReduction

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def firstCoordinateWeight : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def exactWeightIndexSet (p n : ℕ) (e : ℝ) : Set (WittMultiIndex (constantBinaryDegreeVector n)) := {a | indexWeight p 1 a = e}

def lowFirstWeightIndexSet (p n : ℕ) (e ν : ℝ) : Set (WittMultiIndex (constantBinaryDegreeVector n)) := {a | indexWeight p 1 a = e ∧ indexWeight p firstCoordinateWeight a < ν}

def NormalizingAutomorphismExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)), Q ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ →
        σ Q ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) ∧
      ∀ (t : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)),
        Q ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittVariables p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 0) t →
        σ Q ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittLinearForm p n α β) t

def IndexCountingInequality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (lowFirstWeightIndexSet p n e ν).ncard < (exactWeightIndexSet p n e).ncard

end ArithBounds.RothTheorem2
