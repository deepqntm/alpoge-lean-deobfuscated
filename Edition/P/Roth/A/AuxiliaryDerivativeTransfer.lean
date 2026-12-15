/- Reading edition
Monotonicity lemmas for weight-bounded submodules, relation spaces and products of submodules,
plus a coefficient-congruence lemma for vanishing-weight ideals. The main theorem shows that
for a derivative D_I Q of an exact-weight auxiliary polynomial vanishing along the linear forms
alpha_i X + beta_i Y, the renamed product X^K * D_I Q differs from an element of the Roth null
space by an element of the relation space times a weight-bounded submodule.
-/

import P.Roth.E.EffectiveRothParameterReduction
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem vanishingWeightIdeal_congr_coeff {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (CoordPolynomial K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    vanishingWeightIdeal p K dep n f t = vanishingWeightIdeal p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [vanishingWeightIdeal, vanishingWeightIdeal, he]

private theorem weightAtMost_mono_transfer {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep}
        (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem relationSpace_mono {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => weightAtMost_mono_transfer hk hx)

private theorem submodule_mul_le_mul {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (CoordPolynomial K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem renamePairToTriple_transfer_X_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K) =
      transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K := by
  have hu : renamePairToTripleCoords p n ((wittVariables p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1).coeff 0) =
      (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (SevenSlotEmbedding.wittMap_rename_genericWitt (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (sourceDep := constantBinaryDegreeVector n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, transferMap, transferMap, aeval_X, aeval_X, map_pow, hu]

theorem derivativeShift_mem_null_add_relation (hS : GraphRelationReductionLemma) (h6 : ProductVanishingTransfer)
    (h5 : DerivativeLowersVanishingWeight) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p)} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (hFormCoeffEq : ∀ j < n, (wittEvalBinaryForm p n F).coeff j = (∏ i, wittLinearForm p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 e)
    (hQvanishes : ∀ i, Q ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittLinearForm p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (hLamNonneg : 0 ≤ lam)
        (hs : 0 ≤ s)
    (hTauNonneg : 0 ≤ τ 0) (hTau0Le : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (hTau1Le : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (hTau2Le : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : WittMultiIndex (constantBinaryDegreeVector n)) (hI : (t₀ : ℝ) + indexWeight p 1 I ≤ ν) :
    ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) τ
        (rothVanishingThresholds (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => transferMap p _ _ (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials j f)) ^ rothMonomialExponents K
            g j f) 1,
      renamePairToTripleCoords p n
          (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (wittGraphRelationFamily p n F) * weightAtMost p (fun _ : Fin 3 => n)
            (PrimeCoordinates.PrimeFieldClosure p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ constantBinaryDegreeVector n l := fun _ => hn
  have hIdxWeightNonneg : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hDerivVanishes : ∀ i, D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈
      vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittLinearForm p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (hQvanishes i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDerivExact : D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((e : ℝ) - indexWeight p 1 I) :=
    diff_mem_weight_eq I hQ
  have hA : transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈
      vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittEvalBinaryForm p n F) (t₀ : ℝ) := by
    rw [vanishingWeightIdeal_congr_coeff hFormCoeffEq]
    have hProdVanishes := h6 p n d t₀ α β (D p (PrimeCoordinates.PrimeFieldClosure p) I Q)
        ((e : ℝ) - indexWeight p 1 I) hn hd hprim hind hDerivExact hDerivVanishes
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hProdVanishes
  have hXpowExact : transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact homogeneous_lift_exactWeight h0 (isHomogeneous_X_pow _ _)
  have hProdExact := weightedHomog_mul_mem hXpowExact hDerivExact
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF hProdExact
      (by push_cast; linarith) hA hκ hLamNonneg hs
    hTauNonneg hTau0Le hτ1 hTau1Le hτ2 hTau2Le
  rw [Nat.cast_add] at hP
  have hShiftedWeightLe : (K : ℝ) + ((e : ℝ) - indexWeight p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, submodule_mul_le_mul le_rfl (fun x hx => weightAtMost_mono_transfer hShiftedWeightLe hx) hR⟩
  have hPmemWeightK : P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
    weightAtMost_mono_transfer hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - indexWeight p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hPmemWeightTau : P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    weightAtMost_mono_transfer (mul_le_mul_of_nonneg_left (by linarith) hLamNonneg) (Submodule.mem_inf.1 hP).2
  have hRenamedDerivMem : renamePairToTripleCoords p n (D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ∈ weightAtMost p (fun _ : Fin 3 => n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
    SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := Fin.castSucc) (fun _ => rfl)
      (weightAtMost_mono_transfer (by linarith) (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hDerivExact a ha).le))
  have hcases : ∀ (M : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n))
      (u : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n),
      (u = transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {u} ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k
          (wittGraphRelationFamily p n F) ⊔ M) *
        weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : renamePairToTripleCoords p n
        (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ∈
          (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) ⊔ M) * weightAtMost p (fun _ : Fin 3 => n)
                (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := by
        rw [map_mul, renamePairToTriple_transfer_X_pow]
        exact submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hRenamedDerivMem)
      have h2 : renamePairToTripleCoords p n
          (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
          (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) ⊔ M) * weightAtMost p (fun _ : Fin 3 => n)
                (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
        submodule_mul_le_mul
            ((relationSpace_mono (wittGraphRelationFamily p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => weightAtMost_mono_transfer (hShiftedWeightLe.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n)) hPmemWeightK
      rw [one_mul] at this
      exact submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hPmemWeightK, hPmemWeightTau⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [rothCoordinateMonomials, rothMonomialExponents]

end ArithBounds.RothTheorem2
