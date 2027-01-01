/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingPoincare
import RicciFlow.Bamler.Structure.AlmostRadialPairingGradientEnergy
import RicciFlow.Bamler.Structure.AlmostRadialPairingMeanEnergy
import RicciFlow.Bamler.Structure.AlmostRadialPairingParameters
import RicciFlow.Bamler.Structure.AlmostRadialHessianEnergy
import RicciFlow.Bamler.Structure.AlmostRadialGradientEnergy
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy

/-! # Small unweighted radial-coordinate pairing

The alpha=0 second almost-radial inequality of Bamler III,
`eq_almost_radial_2`, with a dimension/band-only threshold and all radii.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

private theorem sqrt_scaled_le {A C r : ℝ} (hr : 0 ≤ r) (hA : A ≤ C * r ^ 2) :
    Real.sqrt A ≤ Real.sqrt C * r := by
  apply (Real.sqrt_le_sqrt hA).trans_eq
  rw [mul_comm C, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, mul_comm]

private theorem pairing_gradient_energy_expression_le
    {n k : ℕ} {ε δ r D H V : ℝ} {Q G : Fin k → ℝ}
    (hr : 0 ≤ r) (hk : k ≤ n)
    (hD : D ≤ almostRadialHessianError n ε δ * r ^ 2)
    (hH : H ≤ 2 * δ / ε)
    (hV : V ≤ ((32 * ((n : ℝ) / 2 + δ / ε) + 192 * (n : ℝ) ^ 2) / ε ^ 2) * r ^ 4)
    (hQ : ∀ j, Q j ≤ 2 * r ^ 2 / ε)
    (hG : ∀ j, G j ≤
      (Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹) * r ^ 2 / ε)
    (i : Fin k) :
    Real.sqrt D * Real.sqrt (Q i) + Real.sqrt H * Real.sqrt V +
      2 * ∑ j, Real.sqrt (G j) * Real.sqrt (Q j) ≤
    (Real.sqrt (almostRadialHessianError n ε δ) * Real.sqrt (2 / ε) +
      Real.sqrt (2 * δ / ε) *
        Real.sqrt ((32 * ((n : ℝ) / 2 + δ / ε) + 192 * (n : ℝ) ^ 2) / ε ^ 2) +
      2 * (n : ℝ) *
        Real.sqrt ((Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹) / ε) *
        Real.sqrt (2 / ε)) * r ^ 2 := by
  let B := Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹
  let C := (32 * ((n : ℝ) / 2 + δ / ε) + 192 * (n : ℝ) ^ 2) / ε ^ 2
  have hq (j : Fin k) : Real.sqrt (Q j) ≤ Real.sqrt (2 / ε) * r :=
    sqrt_scaled_le hr ((hQ j).trans_eq (by ring))
  have hg (j : Fin k) : Real.sqrt (G j) ≤ Real.sqrt (B / ε) * r :=
    sqrt_scaled_le hr ((hG j).trans_eq (by ring))
  have hv : Real.sqrt V ≤ Real.sqrt C * r ^ 2 :=
    sqrt_scaled_le (sq_nonneg r) (hV.trans_eq (by ring))
  have hfirst := mul_le_mul (sqrt_scaled_le hr hD) (hq i)
    (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr)
  have hsecond := mul_le_mul (Real.sqrt_le_sqrt hH) hv
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hj (j : Fin k) : Real.sqrt (G j) * Real.sqrt (Q j) ≤
      Real.sqrt (B / ε) * Real.sqrt (2 / ε) * r ^ 2 := by
    apply (mul_le_mul (hg j) (hq j) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hr)).trans_eq
    ring
  have hsum : (∑ j, Real.sqrt (G j) * Real.sqrt (Q j)) ≤
      (n : ℝ) * (Real.sqrt (B / ε) * Real.sqrt (2 / ε) * r ^ 2) := by
    calc
      _ ≤ ∑ _j : Fin k, Real.sqrt (B / ε) * Real.sqrt (2 / ε) * r ^ 2 :=
        Finset.sum_le_sum (fun j _ => hj j)
      _ = (k : ℝ) * (Real.sqrt (B / ε) * Real.sqrt (2 / ε) * r ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
  calc
    _ ≤ (Real.sqrt (almostRadialHessianError n ε δ) * r) * (Real.sqrt (2 / ε) * r) +
        Real.sqrt (2 * δ / ε) * (Real.sqrt C * r ^ 2) +
        2 * ((n : ℝ) * (Real.sqrt (B / ε) * Real.sqrt (2 / ε) * r ^ 2)) :=
      add_le_add (add_le_add hfirst hsecond) (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by ring
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Each actual radial-coordinate pairing is integrable and epsilon-small
with cubic radius degree, for a uniform dimension/band-only threshold. -/
theorem IsStrongSplittingMap.almostRadial_pairing_l1_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialPairingThreshold (Module.finrank ℝ E) ε) (i : Fin k) :
    let g := S.base.metric
    let F := fun t => ∫ x, |(g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x)| ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 3 := by
  classical
  let g := S.base.metric
  let N := Module.finrank ℝ E
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T r p y
  let P := fun t x => (g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)
  let A := fun (f : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, f t x ∂ν t
  let D := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j t) x).product
        (differential1FormFun (I := I) (y j t) x)))
  let L := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let Q := fun j t x => normGradSqFun (g t) (y j t) x
  let V := fun t x => normGradSqFun (g t) (q t) x
  let G := fun j t x => (g t).inner x (gradientFun (g t) (y j t) x)
    (gradientFun (g t) (y i t) x) - (if j = i then 1 else 0)
  let B := Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹
  let C := (32 * ((N : ℝ) / 2 + δ / ε) + 192 * (N : ℝ) ^ 2) / ε ^ 2
  let U := Real.sqrt (almostRadialHessianError N ε δ) * Real.sqrt (2 / ε) +
    Real.sqrt (2 * δ / ε) * Real.sqrt C +
    2 * (N : ℝ) * Real.sqrt (B / ε) * Real.sqrt (2 / ε)
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hspec := almostRadialPairingThreshold_spec N hε.1
  have hcap := hsmall.trans hspec.2.2.1
  have hdim := hsmall.trans hspec.2.1
  have hη0 : 0 < min ε (16 : ℝ)⁻¹ := lt_min hε.1 (by norm_num)
  have hηsq : (min ε (16 : ℝ)⁻¹) ^ 2 ≤ min ε (16 : ℝ)⁻¹ := by
    have hη1 := (min_le_left ε (16 : ℝ)⁻¹).trans_lt hε.2
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδεhalf : δ ≤ ε / 2 := by
    linarith only [hcap, hηsq, min_le_left ε (16 : ℝ)⁻¹, hε.1]
  have hδε : δ ≤ ε := by linarith only [hδεhalf, hε.1]
  have hhalf : δ ≤ (min ε (1 / 2)) ^ 2 / 32 := hcap.trans
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hη0.le (min_le_min_left ε (by norm_num)) 2) (by norm_num))
  have hquarter : δ ≤ (min ε (1 / 4)) ^ 2 / 2 := by
    have hh := pow_le_pow_left₀ hη0.le (min_le_min_left ε (by norm_num : (16 : ℝ)⁻¹ ≤ 1 / 4)) 2
    linarith only [hcap, hh, sq_nonneg (min ε (1 / 4))]
  have hhessian : δ ≤ (min ε (16 : ℝ)⁻¹) ^ 2 / 2 := by
    linarith only [hcap, sq_nonneg (min ε (16 : ℝ)⁻¹)]
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have horderδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl horderδ.2.le).trans hss.time_domain
  have hw : IsWeaklySplit g K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr⟩
  have hk : k ≤ N := by
    exact_mod_cast hw.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hP := hy.almostRadial_pairing_l1_integrable_and_le hS hK hg ha hTb hflowδ
    hδ hε hδε hr i
  have hGrad := hy.almostRadial_pairing_gradient_integrable_and_le hS hK hg ha hTb hcarrier
    hδ hε hδε hr i
  have hL := hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb
    ((Ioo_subset_Ioo le_rfl horderδ.2.le).trans hflowδ) hcarrier hδ hε hδεhalf hr i
  have hV := hy.almostRadial_gradient_energy_integrable_and_le hss hS hK hg ha hTb hflowδ
    hε hquarter
  have hQ (j : Fin k) := hy.gradient_second_time_moment_integrable_and_le hS hK hg ha hTb
    hflowδ hcarrier hδ hε hr hhalf j
  have hG (j : Fin k) := hy.gram_second_time_moment_integrable_and_le hS hK hg ha hTb
    hflowδ hcarrier hδ hε hr hhalf j i
  have hVn : A V ≤ C * r ^ 4 := by
    have hksq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_le.mpr hk) 2
    calc
      _ ≤ (32 * ((N : ℝ) / 2 + δ / ε) + 192 * (k : ℝ) ^ 2) * r ^ 4 / ε ^ 2 := hV.2
      _ ≤ (32 * ((N : ℝ) / 2 + δ / ε) + 192 * (N : ℝ) ^ 2) * r ^ 4 / ε ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hksq (by norm_num)))
            (pow_nonneg hr.le 4)) (sq_nonneg ε)
      _ = _ := by ring
  have hm := hy.almostRadial_pairing_mean_quantitative_bound hS hK hg ha hTb hflowδ
    hcarrier hδ hε hr hhalf i
  have hmean : (∫ t in s..d, |∫ x, P t x ∂ν t|) ≤
      (4 * Real.sqrt (2 * (N : ℝ) * δ) / ε ^ 2 +
        4 * (N : ℝ) * Real.sqrt (B / ε) / ε) * r ^ 3 := by
    apply hm.2.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le 3)
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by norm_num)) (Real.sqrt_nonneg _)) hε.1.le
  have hcoef : Real.sqrt (Real.pi * (r ^ 2 / ε)) = Real.sqrt (Real.pi / ε) * r := by
    rw [show Real.pi * (r ^ 2 / ε) = r ^ 2 * (Real.pi / ε) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_comm]
  have hD := hy.almostRadial_hessian_energy_integrable_and_le hss hst hS hK hg ha hTb hflow
    hε hhessian hdim
  have henergy : A (fun t x => Real.sqrt (normGradSqFun (g t) (P t) x)) ≤ U * r ^ 2 :=
    hGrad.2.trans (pairing_gradient_energy_expression_le hr.le hk hD.2 hL hVn
      (fun j => (hQ j).2) (fun j => (hG j).2) i)
  have hb := hP.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left henergy (Real.sqrt_nonneg _)) hmean)
  rw [hcoef] at hb
  have he : (Real.sqrt (Real.pi / ε) * r) * (U * r ^ 2) +
      (4 * Real.sqrt (2 * (N : ℝ) * δ) / ε ^ 2 +
        4 * (N : ℝ) * Real.sqrt (B / ε) / ε) * r ^ 3 =
      almostRadialPairingError N ε δ * r ^ 3 := by
    dsimp only [U, B, C, almostRadialPairingError]
    ring
  exact ⟨hP.1, (hb.trans_eq he).trans
    (mul_le_mul_of_nonneg_right (hspec.2.2.2 δ ⟨hδ, hsmall⟩) (pow_nonneg hr.le 3))⟩


/-- The sum over all coordinates satisfies the unweighted second almost-radial
inequality. Its threshold is positive and depends only on dimension and epsilon. -/
theorem IsStrongSplittingMap.almostRadial_pairing_sum_l1_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialPairingThreshold (Module.finrank ℝ E)
      (ε / ((Module.finrank ℝ E : ℝ) + 1))) :
    let g := S.base.metric
    let F := fun i t => ∫ x, |(g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x)| ∂conjugateKernelMeasure g K T p t
    (∀ i, IntegrableOn (F i) (Icc (splittingStart T ε r) (splittingEnd T ε r))) ∧
      (∑ i : Fin k, ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F i t) ≤
        ε * r ^ 3 := by
  classical
  let N := Module.finrank ℝ E
  let η := ε / ((N : ℝ) + 1)
  let g := S.base.metric
  let F := fun i t => ∫ x, |(g t).inner x
    (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
    (gradientFun (g t) (y i t) x)| ∂conjugateKernelMeasure g K T p t
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hη0 : 0 < η := div_pos hε.1 hden
  have hηε : η ≤ ε := div_le_self hε.1.le (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨hη0, hηε.trans_lt hε.2⟩
  have hdim := hsmall.trans (almostRadialPairingThreshold_spec N hη0).2.1
  have hw : IsWeaklySplit g K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using
      ⟨y, hy.isWeakSplittingMap hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos⟩
  have hk : k ≤ N := by
    exact_mod_cast hw.dimension_le_of_small_epsilon hK hg ha hTb
      hss.epsilon_pos hss.radius_pos hdim
  have hstart : splittingStart T η r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hss.radius_pos
  have horderη := splitting_time_order (T := T) hη.1 hη.2 hss.radius_pos
  have hb (i : Fin k) : IntegrableOn (F i)
      (Icc (splittingStart T η r) (splittingEnd T η r)) ∧
      (∫ t in (splittingStart T η r)..(splittingEnd T η r), F i t) ≤ η * r ^ 3 :=
    hy.almostRadial_pairing_l1_small hss hst hS hK hg ha hTb hflow hη hsmall i
  have hp (i : Fin k) :
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F i t) ≤ η * r ^ 3 :=
    (intervalIntegral.integral_mono_interval (μ := volume) hstart horder.1.le hend
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le horderη.1.le).mpr (hb i).1)).trans (hb i).2
  refine ⟨fun i => (hb i).1.mono_set hsub, ?_⟩
  calc
    _ ≤ ∑ _i : Fin k, η * r ^ 3 := Finset.sum_le_sum (fun i _ => hp i)
    _ = (k : ℝ) * (η * r ^ 3) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * (η * r ^ 3) :=
      mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one))
        (mul_nonneg hη0.le (pow_nonneg hss.radius_pos.le 3))
    _ = ε * r ^ 3 := by dsimp only [η]; field_simp

end RicciFlow.Bamler.Structure
