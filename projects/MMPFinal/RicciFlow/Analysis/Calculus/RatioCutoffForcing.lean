/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RatioCutoffJetBounds

/-! # Finite weighted jets of ratio-cutoff forcing

The actual scalar forcing `ν (a * r / H) * ν (A * H / I) / H ^ 2` is bounded
from the finite jets of its original inputs. The positive value bounds are only
at the evaluation point, and local `C^N` hypotheses supply the needed germs.
There is no upper value bound and no bound on an accumulated primitive.
-/

noncomputable section
open scoped ContDiff

/-- One constant controls all jets through a fixed finite order of the actual
ratio-cutoff forcing. It is chosen before the input functions, point, positive
frozen scales, and both real amplitudes. Only lower values and positive-order
jets of the original inputs are assumed; order zero is included in the result. -/
theorem exists_uniform_weighted_ratio_cutoff_forcing_bound (ν : ℝ → ℝ) (N : ℕ)
    (hν : ContDiff ℝ N ν) (L U cLeft cRight cH cI Mr MH MI : ℝ)
    (hcH : 0 < cH) (hcI : 0 < cI) (hMr : 0 ≤ Mr) (hMH : 0 ≤ MH) (hMI : 0 ≤ MI)
    (hleft : ∀ x ≤ L, ν x = cLeft) (hright : ∀ x, U ≤ x → ν x = cRight) :
    ∃ K ≥ 1, ∀ {r H I : ℝ → ℝ} {t : ℝ}, ContDiffAt ℝ N r t →
      ContDiffAt ℝ N H t → ContDiffAt ℝ N I t → ∀ {q τ : ℝ}, 0 < q → 0 < τ →
      q ≤ r t → cH * q ≤ H t → cI * q ≤ I t →
      (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i r t‖ ≤ q * Mr) →
      (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i H t‖ ≤ q * MH) →
      (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i I t‖ ≤ q * MI) →
      ∀ a A : ℝ, ∀ n ≤ N,
        τ ^ n * ‖iteratedDeriv n
          (fun s => ν (a * r s / H s) * ν (A * H s / I s) / H s ^ 2) t‖ ≤ K / q ^ 2 := by
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_uniform_weighted_ratio_cutoff_bound
    ν N hν L U cLeft cRight cH Mr MH hcH hMr hMH hleft hright
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_uniform_weighted_ratio_cutoff_bound
    ν N hν L U cLeft cRight (cI / cH) (MH / cH) (MI / cH)
    (div_pos hcI hcH) (div_nonneg hMH hcH.le) (div_nonneg hMI hcH.le) hleft hright
  obtain ⟨C, hC, hpower⟩ := Real.exists_uniform_weighted_iteratedDeriv_rpow_bound
    (-2) N (l := 1) (u := 1) (by norm_num)
  let D : ℝ := N.factorial * C * (max 1 (MH / cH)) ^ N / cH ^ 2
  let B : ℝ := 2 ^ N * B₁ * B₂
  let K : ℝ := max 1 (2 ^ N * B * D)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hB₁0 : 0 ≤ B₁ := zero_le_one.trans hB₁
  have hB₂0 : 0 ≤ B₂ := zero_le_one.trans hB₂
  have hD : 0 ≤ D := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨K, le_max_left _ _, ?_⟩
  intro r H I t hr hH hI q τ hq hτ hqr hqH hqI hrjet hHjet hIjet a A n hn
  have hH0 : 0 < H t := (mul_pos hcH hq).trans_le hqH
  have hI0 : 0 < I t := (mul_pos hcI hq).trans_le hqI
  have hbI : cI / cH * (cH * q) ≤ I t := by
    convert hqI using 1
    field_simp
  have hHjet' (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) :
      τ ^ i * ‖iteratedDeriv i H t‖ ≤ cH * q * (MH / cH) := by
    convert hHjet i hi hin using 1
    field_simp
  have hIjet' (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) :
      τ ^ i * ‖iteratedDeriv i I t‖ ≤ cH * q * (MI / cH) := by
    convert hIjet i hi hin using 1
    field_simp
  have hHrel (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) :
      τ ^ i * ‖iteratedDeriv i H t‖ ≤ H t * (MH / cH) :=
    (hHjet' i hi hin).trans
      (mul_le_mul_of_nonneg_right hqH (div_nonneg hMH hcH.le))
  let f : ℝ → ℝ := fun s => ν (a * r s / H s)
  let g : ℝ → ℝ := fun s => ν (A * H s / I s)
  have hf : ContDiffAt ℝ N f t := hν.contDiffAt.comp t
    ((contDiffAt_const.mul hr).div hH hH0.ne')
  have hg : ContDiffAt ℝ N g t := hν.contDiffAt.comp t
    ((contDiffAt_const.mul hH).div hI hI0.ne')
  have hfb (i : ℕ) (hi : i ≤ N) : τ ^ i * ‖iteratedDeriv i f t‖ ≤ B₁ :=
    hb₁ hr hH hq hτ hqr hqH hrjet hHjet a i hi
  have hgb (i : ℕ) (hi : i ≤ N) : τ ^ i * ‖iteratedDeriv i g t‖ ≤ B₂ :=
    hb₂ hH hI (mul_pos hcH hq) hτ hqH hbI hHjet' hIjet' A i hi
  have hfg (i : ℕ) (hi : i ≤ N) :
      τ ^ i * ‖iteratedDeriv i (fun s => f s * g s) t‖ ≤ B := by
    apply (norm_iteratedDeriv_mul_le_of_weighted_bounds i
      (hf.of_le (by exact_mod_cast hi)) (hg.of_le (by exact_mod_cast hi)) hτ
      (fun j hj => hfb j (hj.trans hi)) (fun j hj => hgb j (hj.trans hi))).trans
    dsimp [B]
    gcongr
    norm_num
  have hp (i : ℕ) (hi : i ≤ N) :
      τ ^ i * ‖iteratedDeriv i (fun s => (H s ^ 2)⁻¹) t‖ ≤ D / q ^ 2 := by
    have hh := hpower hH hH0 hτ (by simp) (by simp) (MH / cH) hHrel i hi
    have he (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      simp
    simp only [he] at hh
    apply hh.trans
    calc
      (H t ^ 2)⁻¹ * (i.factorial * C * (max 1 (MH / cH)) ^ i) ≤
          (cH * q)⁻¹ ^ 2 * (N.factorial * C * (max 1 (MH / cH)) ^ N) := by
        rw [inv_pow]
        gcongr
        exact le_max_left 1 (MH / cH)
      _ = D / q ^ 2 := by dsimp [D]; field_simp
  have hprod := norm_iteratedDeriv_mul_le_of_weighted_bounds n
    ((hf.mul hg).of_le (by exact_mod_cast hn))
    (((hH.pow 2).inv (pow_ne_zero _ hH0.ne')).of_le (by exact_mod_cast hn)) hτ
    (fun i hi => hfg i (hi.trans hn)) (fun i hi => hp i (hi.trans hn))
  change τ ^ n * ‖iteratedDeriv n (fun s => f s * g s / H s ^ 2) t‖ ≤ K / q ^ 2
  simp only [div_eq_mul_inv] at hprod ⊢
  apply hprod.trans
  calc
    2 ^ n * B * (D * (q ^ 2)⁻¹) ≤ (2 ^ N * B * D) * (q ^ 2)⁻¹ := by
      rw [← mul_assoc]
      gcongr
      norm_num
    _ ≤ K * (q ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
