/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Analysis.Heat.Evolving.HeatGaussianMomentControl

/-! # A strong-coordinate Gaussian moment induction step

The actual Gram and coordinate moment bounds supply every budget except
for the preceding Gaussian error in the accepted heat recurrence. This is
the one-step argument for Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`, `eq_yi_2m_bound`. The higher-moment
coefficient retains epsilon while eta can tend to zero. The conclusion
keeps the homogeneous radius power, and agrees literally with the source
at unit radius.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual strong-map budgets propagate a previous Gaussian moment error. -/
theorem IsStrongSplittingMap.gaussian_even_moment_step_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
  {a b T δ ε η r t A : ℝ} {z : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
  (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
  (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
  (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
  (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
  (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
  (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hη : 0 < η) (hηε : η ≤ ε) (hr : 0 < r)
  (hsmall : δ ≤ min (η ^ 2 / 32) (η ^ 3 / (9 * ((3 : ℝ) ^ η⁻¹) ^ 2)))
  (hdegree : 4 * (m + 1 : ℝ) ≤ η⁻¹) (hA : 0 ≤ A) (i : Fin k)
  (hprevious : ∀ s ∈ Icc (splittingStart T ε r) (splittingEnd T η r),
    |(∫ x, y i s x ^ (2 * m) ∂conjugateKernelMeasure S.base.metric K T z s) -
      (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - s) ^ m| ≤ A * r ^ (2 * m))
  (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T η r)) :
  |(∫ x, y i t x ^ (2 * (m + 1)) ∂conjugateKernelMeasure S.base.metric K T z t) -
    (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - t) ^ (m + 1)| ≤
    r ^ (2 * (m + 1)) *
      (((4 * (2 * m + 1 : ℝ)) ^ (m + 1) +
        (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ)) * η ^ (m + 1) +
        ((2 * m + 2 : ℝ) * (2 * m + 1) / ε) *
          (A + Real.sqrt η * (4 * (4 * m + 1 : ℝ) / ε) ^ m)) := by
  let d := splittingEnd T η r
  let g := S.base.metric
  let ν := fun s => conjugateKernelMeasure g K T z s
  let C := 4 * (4 * m + 1 : ℝ) / ε
  let L := C ^ m * r ^ (2 * m)
  let F := (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ)
  let B := (4 * (2 * m + 1 : ℝ)) ^ (m + 1)
  let c := (2 * m + 2 : ℝ) * (2 * m + 1)
  have hε0 : 0 < ε := hε.1
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη1.le)]
  have hsmall32 := hsmall.trans (min_le_left _ _)
  have hδη : δ ≤ η := by linarith only [hsmall32, hηsq, hη]
  have hδ1 : δ ≤ 1 := hδη.trans hη1.le
  have hsmall2 : δ ≤ η ^ 2 / 2 := by nlinarith only [hsmall32, sq_nonneg η]
  have hsubδ : Icc (splittingStart T η r) d ⊆
      Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδη) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hδη (sq_nonneg r)) T)
  have hstart : splittingStart T η r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη hηε) (sq_nonneg r)) T
  have hband : Icc (splittingStart T ε r) d ⊆ Icc (splittingStart T η r) d :=
    Icc_subset_Icc hstart le_rfl
  have htd : t ≤ d := ht.2
  have hdT : d < T := (splitting_time_order hη hη1 hr).2
  have htdband : Icc t d ⊆ Icc (splittingStart T ε r) d :=
    Icc_subset_Icc ht.1 le_rfl
  have htdδ := htdband.trans (hband.trans hsubδ)
  have hgap (s : ℝ) (hs : s ∈ Icc (splittingStart T ε r) d) :
      T - s ≤ r ^ 2 / ε := by
    have hh := hs.1
    dsimp only [splittingStart] at hh
    rw [div_eq_mul_inv]
    linarith only [hh]
  have hmoment (l : ℕ) (hl : 1 ≤ l) (hlη : (2 * l : ℝ) ≤ η⁻¹)
      (s : ℝ) (hs : s ∈ Icc (splittingStart T η r) d) :
      (∫ x, y i s x ^ (2 * l) ∂ν s) ≤ (4 * (2 * l - 1 : ℝ) * (T - s)) ^ l := by
    have hh := hy.even_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη, hη1⟩ hsmall2 hr hs hl hlη i
    have hlpos : 0 ≤ 2 * l - (1 : ℝ) := by
      have hlreal : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith only [hlreal]
    have hsT : 0 ≤ T - s := sub_nonneg.mpr (hs.2.trans hdT.le)
    have hb : 2 * (2 * l - 1 : ℝ) * (T - s) * (1 + δ) ≤
        4 * (2 * l - 1 : ℝ) * (T - s) := by
      nlinarith only [mul_nonneg (mul_nonneg hlpos hsT) (sub_nonneg.mpr hδ1)]
    exact hh.trans (pow_le_pow_left₀ (by positivity) hb l)
  have hgradient (s : ℝ) (hs : s ∈ Ioo t d) :
      (∫ x, (normGradSqFun (g s) (y i s) x - 1) ^ 2 ∂ν s) ≤ η := by
    have hh := hy.gram_rpow_integral_small hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη, hη1⟩ hsmall hr (hband (htdband (Ioo_subset_Icc_self hs)))
      (p := 2) ⟨by norm_num, by nlinarith only [hdegree, Nat.cast_nonneg (α := ℝ) m]⟩ i i
    simpa only [ite_true, Real.rpow_two, sq_abs, normGradSqFun_def,
      gradient_eq_gradFun] using hh
  have hhigh (s : ℝ) (hs : s ∈ Ioo t d) :
      (∫ x, y i s x ^ (4 * m) ∂ν s) ≤ L ^ 2 := by
    have hsband := htdband (Ioo_subset_Icc_self hs)
    have hsη := hband hsband
    by_cases hm : m = 0
    · subst m
      let := hK.isProbabilityMeasure_conjugate (ha.trans (hsubδ hsη).1)
        (hs.2.trans hdT).le hTb z
      simp [L, ν, g]
    · have hm1 : 1 ≤ 2 * m := by omega
      have hmη : (2 * (2 * m : ℕ) : ℝ) ≤ η⁻¹ := by
        push_cast
        linarith only [hdegree]
      have hh := hmoment (2 * m) hm1 hmη s hsη
      have hbase : 4 * (2 * (2 * m : ℕ) - 1 : ℝ) * (T - s) ≤ C * r ^ 2 := by
        calc
          _ ≤ 4 * (4 * m + 1 : ℝ) * (r ^ 2 / ε) :=
            mul_le_mul (by push_cast; linarith) (hgap s hsband)
              (sub_nonneg.mpr (hs.2.trans hdT).le) (by positivity)
          _ = _ := by dsimp only [C]; ring
      have hmcast : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hcoeff0 : 0 ≤ (2 * (2 * m : ℕ) - 1 : ℝ) := by push_cast; linarith only [hmcast]
      have hsT : 0 ≤ T - s := sub_nonneg.mpr (hs.2.trans hdT).le
      have hpow := hh.trans (pow_le_pow_left₀ (by positivity) hbase (2 * m))
      have heq : (C * r ^ 2) ^ (2 * m) = L ^ 2 := by
        dsimp only [L]
        rw [mul_pow, mul_pow]
        ring
      simpa only [show 2 * (2 * m) = 4 * m by omega, heq] using hpow
  have hdη : d ∈ Icc (splittingStart T η r) d :=
    ⟨(splitting_time_order hη hη1 hr).1.le, le_rfl⟩
  have hdgap : T - d = η * r ^ 2 := by dsimp only [d, splittingEnd]; ring
  have hterminal : |(∫ x, y i d x ^ (2 * (m + 1)) ∂ν d) - F * (T - d) ^ (m + 1)| ≤
      (B + F) * η ^ (m + 1) * r ^ (2 * (m + 1)) := by
    have hh := hmoment (m + 1) (by omega)
      (by push_cast; linarith only [hdegree, Nat.cast_nonneg (α := ℝ) m]) d hdη
    have hb : (∫ x, y i d x ^ (2 * (m + 1)) ∂ν d) ≤
        B * η ^ (m + 1) * r ^ (2 * (m + 1)) := by
      rw [hdgap] at hh
      have he : 4 * (2 * ((m + 1 : ℕ) : ℝ) - 1) = 4 * (2 * m + 1 : ℝ) := by
        push_cast
        ring
      rw [he] at hh
      simpa only [B, mul_pow, pow_mul, mul_assoc] using hh
    have h0 : 0 ≤ (∫ x, y i d x ^ (2 * (m + 1)) ∂ν d) :=
      integral_nonneg (fun x => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    have hF : 0 ≤ F := by dsimp only [F]; positivity
    have ht0 := mul_nonneg hF (pow_nonneg (sub_nonneg.mpr hdT.le) (m + 1))
    have htri := abs_add_le (∫ x, y i d x ^ (2 * (m + 1)) ∂ν d)
      (-(F * (T - d) ^ (m + 1)))
    rw [abs_neg, ← sub_eq_add_neg] at htri
    rw [abs_of_nonneg h0, abs_of_nonneg ht0, hdgap] at htri
    rw [hdgap]
    calc
      _ ≤ (B * η ^ (m + 1) * r ^ (2 * (m + 1))) + F * (η * r ^ 2) ^ (m + 1) :=
        htri.trans (add_le_add hb le_rfl)
      _ = (B + F) * η ^ (m + 1) * r ^ (2 * (m + 1)) := by
        rw [mul_pow, ← pow_mul]
        ring
  have hc := conjugate_heat_gaussian_moment_error_le_of_bounds hK hg
    (ha.trans (htdδ ⟨le_rfl, htd⟩).1) htd hdT.le hTb z (y i)
    ((hy.smooth i).mono (prod_mono htdδ Subset.rfl))
    (fun s hs x => (hy.heat i s (htdδ (Ioo_subset_Icc_self hs)) x).hasDerivAt
      (Icc_mem_nhds ((htdδ ⟨le_rfl, htd⟩).1.trans_lt hs.1)
        (hs.2.trans_le (htdδ ⟨htd, le_rfl⟩).2))) m
    (fun s hs => hprevious s (htdband (Ioo_subset_Icc_self hs))) hgradient hhigh
  have hL : 0 ≤ L := by dsimp only [L, C]; positivity
  rw [Real.sqrt_sq hL] at hc
  have hlength : d - t ≤ r ^ 2 / ε := by
    linarith only [hgap t ht, hdT]
  have hsource : 0 ≤ A * r ^ (2 * m) + Real.sqrt η * L := by positivity
  have hlengthbound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlength (show 0 ≤ c by dsimp [c]; positivity)) hsource
  have hb := hc.trans (add_le_add hterminal hlengthbound)
  convert hb using 1
  dsimp only [B, F, c, L, C, ν, g]
  ring

end RicciFlow.Bamler.Structure
