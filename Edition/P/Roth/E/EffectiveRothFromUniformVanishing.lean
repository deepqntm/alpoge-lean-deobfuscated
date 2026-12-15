/- Reading edition
Puts the Roth-type pipeline together. It first gives elementary bounds on the polynomial Roth
index and monotonicity facts about coprime form value log bounds. Then, from a uniform integer
vanishing bound B together with the selection, restricted-range and Chernoff transfer
hypotheses, it derives coprime form value bounds and Roth-type approximation with explicit
constants. When B is computable, those bounds are computable as well.
-/

import P.Roth.R.RothParameterStatements
import P.Roth.P.PolynomialRothConstantComputability
import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.Roth.W.WeightedRothReductions

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues

theorem polynomialRothIndexBound_bounds (n d t : ℕ) : n ≤ polynomialRothIndexBound n d t ∧ 3 ≤ polynomialRothIndexBound n d t ∧ 4 * (d + 2) ≤ polynomialRothIndexBound n d
    t := by
  unfold polynomialRothIndexBound polynomialHTwoBound
  generalize polynomialCertificateDegreeBound (2 * (n - 1)) (rothBaseParameter n d t) = a
  generalize rothDegreeCorrection n d t = b
  generalize rothBaseParameter n d t = c
  omega

theorem coprimeFormValueLogBound_of_combinedExponent {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : CoprimeFormValueLogBound d (κ + β) 0 C F) :
    CoprimeFormValueLogBound d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem coprimeFormValueLogBound_mono_exponent {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : CoprimeFormValueLogBound d κ β' C F) : CoprimeFormValueLogBound d κ β C F := by
  intro x y hxy hm hH
  have hL := WeightedRothBounds.log_binaryPolyCoeffL1Norm_nonneg F
  have h0 : 0 ≤ Real.log (binaryPointSupNorm x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem coprimeFormValueLogBoundFamily_of_selection {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 (polynomialRothIndexBound n d t) (J₀ n (polynomialRothIndexBound n d t)) (Q n (polynomialRothIndexBound n d t)))
    (hP : RothParametersExistWith polynomialRothIndexBound adm) (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) :
    CoprimeFormValueLogBoundFamily adm fun n d t => fullRangeConstant
        (logHeightThresholdConstant (J₀ n (polynomialRothIndexBound n d t)) (Q n (polynomialRothIndexBound n d t)) (polynomialRothIndexBound n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact coprimeFormValueLogBound_of_combinedExponent (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem primeSelectionBound_of_uniformIntegerVanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (n d t : ℕ) (hn : 2 ≤ n) :
    PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 (polynomialRothIndexBound n d t) (B (polynomialRothIndexBound n d t)) (B (polynomialRothIndexBound n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (polynomialRothIndexBound n d t)
    (by rw [Fintype.card_fin]; exact (polynomialRothIndexBound_bounds n d t).2.1)
    (by rw [Fintype.card_unit]; have := (polynomialRothIndexBound_bounds n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (polynomialRothIndexBound_bounds n d t).2.1; omega)
    (by omega) (polynomialRothIndexBound_bounds n d t).1 (by have := (polynomialRothIndexBound_bounds n d t).2.1; omega)

theorem effectiveCoprimeFormValueBound_of_withConstant {C : ℕ → ℕ → ℕ → ℕ} (h : CoprimeFormValueBoundWithConstant C) : EffectiveCoprimeFormValueBound := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ hKappaUpper F hF =>
    coprimeFormValueLogBound_mono_exponent (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem effectiveRothTypeApproximation_of_withConstant {C : ℕ → ℕ → ℕ} (h : RothTypeApproximationWithConstant C) : EffectiveRothTypeApproximation := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem coprimeFormValueBoundWithConstant_of_uniformVanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissible) (hL
    : SelectionImpliesRestrictedRangeBound)
    (hS : RestrictedRangeImpliesFullBound) :
    CoprimeFormValueBoundWithConstant (polynomialRothConstantFromSelection B) :=
  coprimeFormValueLogBoundFamily_of_selection (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => primeSelectionBound_of_uniformIntegerVanishing hB n d t hn)
    hP hL hS

theorem rothTypeApproximationWithConstant_of_uniformVanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hParamsChernoff : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissibleChernoff)
    (hL : SelectionImpliesRestrictedRangeBound)
    (hS : RestrictedRangeImpliesFullBound) (hR : ChernoffImpliesRothApproximation) : RothTypeApproximationWithConstant (rothConstantFromChernoff (polynomialRothConstantFromSelection B)) :=
  hR _ (coprimeFormValueLogBoundFamily_of_selection (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => primeSelectionBound_of_uniformIntegerVanishing hB n d t hn) hParamsChernoff hL hS)

theorem computableRothTypeApproximation_of_uniformVanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hBComputable : Computable B)
    (hc : PolynomialRothConstantComputable)
    (hParamsChernoff : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissibleChernoff) (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound)
        (hR : ChernoffImpliesRothApproximation) : ComputableRothTypeApproximation :=
  ⟨_, (hc B hBComputable).2, rothTypeApproximationWithConstant_of_uniformVanishing hB hParamsChernoff hL hS hR⟩

theorem computableCoprimeFormValueBound_of_uniformVanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hBComputable : Computable B)
    (hc : PolynomialRothConstantComputable) (hP : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissible)
    (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) : ComputableCoprimeFormValueBound :=
  ⟨_, (hc B hBComputable).1, coprimeFormValueBoundWithConstant_of_uniformVanishing hB hP hL hS⟩

end ArithBounds.RothTheorem2
