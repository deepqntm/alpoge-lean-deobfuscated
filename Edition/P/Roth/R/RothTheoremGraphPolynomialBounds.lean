/- Reading edition
Polynomial bound certificates for the polynomials used in the Roth theorem setup: the graph
relation polynomial of a homogeneous binary form satisfies the degree and coefficient-height
bound, and so do the coordinate monomials. It also checks that the graph point is a zero of the
graph relation polynomial and computes the evaluations of the coordinate monomials at the graph
point.
-/

import P.Roth.R.RothParameterStatements
import P.Roth.W.WeightedRothLiouvilleBound

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

theorem graphRelationPoly_polynomialBound_of_isHomogeneous {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ binaryPolyCoeffL1Norm F) (hQ : (Q : ℝ) * Real.log (binaryPolyCoeffL1Norm F) ≤ J) (j : Unit) :
    PolynomialBound k Q J (graphRelationPoly F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := WeightedRothBounds.Liouville.integerLogHeight_le_log_of_abs_le hL
      (WeightedRothBounds.Liouville.abs_coeff_graphRelationPoly_le_binaryPolyCoeffL1Norm F hL a j)
    have h2 : (Q : ℝ) * integerLogHeight ((graphRelationPoly F j).coeff a) ≤ Q * Real.log (binaryPolyCoeffL1Norm F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem eval_graphPoint_graphRelationPoly_eq_zero (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (graphPoint F x y) (graphRelationPoly F j)
    = 0 := by
  simp only [graphRelationPoly, map_sub, eval_X, eval_rename]
  have hGraphCompCastSucc : (graphPoint F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hGraphCompCastSucc]
  exact sub_self _

theorem rothCoordinateMonomials_polynomialBound {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hIndexJ : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    PolynomialBound k Q J (rothCoordinateMonomials j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → PolynomialBound k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [WeightedRothBounds.Liouville.integerLogHeight_eq_zero_of_abs_le_one (hc a), mul_zero]
      exact hIndexJ⟩
  have hX : ∀ i : Fin 3, PolynomialBound k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : PolynomialBound k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem eval_graphPoint_rothCoordinateMonomials_zero (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (graphPoint F x y) (rothCoordinateMonomials 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [rothCoordinateMonomials, graphPoint]

theorem eval_graphPoint_rothCoordinateMonomials_succ (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (graphPoint F x y) (rothCoordinateMonomials (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [rothCoordinateMonomials, graphPoint]

end ArithBounds.RothTheorem2
