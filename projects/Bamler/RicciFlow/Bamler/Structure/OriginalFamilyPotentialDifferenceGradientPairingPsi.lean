/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.ContinuousExtendedModulus
import RicciFlow.Bamler.Structure.OriginalFamilyPotentialDifferenceGradientPairing
import RicciFlow.Analysis.Heat.Evolving.MomentMeanCalibration
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity

/-! # A canonical mean and modulus for original gradient pairings -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure
universe u v w z
private local instance {X : Type w} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type w} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- The ordinary error about the canonical spacetime mean has a continuous extended modulus. -/
theorem exists_original_family_potentialDifference_gradient_pairing_psi :
    ∀ (n : ℕ) (hn : 0 < n),
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀ / 2
    let X := {z : ℝ × ℝ × ℝ × ℝ //
      z.2.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2.1 ≤ z.2.2.2}
    let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
    ∃ δ₀ : C(X, ℝ), ∃ hδ₀ : ∀ x, δ₀ x ∈ Ioc (0 : ℝ) (1 / 10),
      ∃ Ψ : C(X × {r : ℝ // 0 < r}, ℝ≥0∞),
      (∀ z, 0 < Ψ z) ∧
      TendstoLocallyUniformly
        (fun s : {r : ℝ // 0 < r} => fun x => Ψ (x, s)) (fun _ => 0)
        (Filter.comap (fun s : {r : ℝ // 0 < r} => s.1) (𝓝[>] (0 : ℝ))) ∧
      (∀ (x : X) (s : {r : ℝ // 0 < r}), δ₀ x ≤ s.1 → Ψ (x, s) = ⊤) ∧
      ∀ x : X,
      let Y := x.1.1
      let D := x.1.2.1
      let θ := x.1.2.2.1
      let L := x.1.2.2.2
      ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = n),
      letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
      (hinterval : OrdConnected J.carrier) (_hregular : interior J.carrier ⊆ J.regular)
      (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier),
      let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
      let hK := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
        hflow.metric_local_extension
      ∀ {ι : Type z} {δ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι)
        (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
        (horder : ∀ i, U i₀ ≤ U i) (_hgap : ∀ i, U i - U i₀ ≤ κ * θ)
        (hsmall : δ ≤ δ₀ x)
        (_hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i)),
      let T := U i₀
      let a := splittingStart T δ 1
      let haT : a < T := sub_lt_self T
        (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
      let haU : ∀ i, splittingStart (U i) δ 1 < U i := fun i => sub_lt_self (U i)
        (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
      let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i => hinterval.out
        ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
      let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
      let hav : a ≤ T - 10 := by
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans (hδ₀ x).2
        have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
        norm_num at hinv
        simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
      let haw : a ≤ T - 1 := hav.trans (by linarith)
      let hwT : T - 1 ≤ T := by linarith
      let hvT : T - 10 ≤ T := by linarith
      (∀ i, (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw (hwT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs i)
          hav hvT (horder i) (p i₀))).toReal ≤ D) →
      Icc (T - L) (T - θ) ⊆ J.carrier ∧
      let g := S.base.metric
      let u := fun k => kernelPotentialDifference g K T (U k) 1 (p i₀) (p k)
      let ν := fun t => conjugateKernelMeasure g K T (p i₀) t
      let P := fun i j t x => (g t).inner x
        (gradFun (g t) (u i t) x) (gradFun (g t) (u j t) x)
      let q := fun i j => (∫ t in (T - L)..(T - θ), ∫ x, P i j t x ∂ν t) / (L - θ)
      ∀ i j,
      IntegrableOn (fun t => ∫ x, P i j t x ∂ν t) (Icc (T - L) (T - θ)) ∧
      IntegrableOn (fun t => ∫ x, |P i j t x - q i j| ∂ν t) (Icc (T - L) (T - θ)) ∧
        ENNReal.ofReal (∫ t in (T - L)..(T - θ), ∫ x, |P i j t x - q i j| ∂ν t) ≤
          Ψ (x, ⟨δ, (h i₀).epsilon_pos⟩) := by
  classical
  intro n hn α₀ κ X
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  dsimp only
  let Ω := {r : ℝ // 0 < r}
  let one : Ω := ⟨1, zero_lt_one⟩
  let half : C(Ω, Ω) :=
    ⟨fun r => ⟨r.1 / 2, div_pos r.2 (by norm_num)⟩,
      (continuous_subtype_val.div_const 2).subtype_mk _⟩
  obtain ⟨d, hd, hfamily⟩ :=
    exists_continuous_original_family_potentialDifference_gradient_pairing_cutoff.{u, v, w, z}
      n hn
  let dhalf : C(X × Ω, ℝ) := d.comp ((ContinuousMap.id X).prodMap half)
  let δ₀ : C(X, ℝ) :=
    dhalf.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X one))
  have hδ₀ : ∀ x, δ₀ x ∈ Ioc (0 : ℝ) (1 / 10) := fun x => hd (x, half one)
  obtain ⟨Ψ, hΨ, hlimit, htop, hmajor⟩ :=
    TopologicalSpace.exists_continuous_positive_extended_modulus dhalf
      (fun q => (hd (q.1, half q.2)).1)
  refine ⟨δ₀, hδ₀, Ψ, hΨ, hlimit, ?_, ?_⟩
  · exact fun x r hr => htop x r hr
  intro x E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  intro J S hinterval hregular hflow ι δ U p i₀ h horder hgap hsmall hanchor hD
  have hbase := hfamily x (half one) (I := I) hdim S hinterval hregular hflow U p i₀
    h horder hgap hsmall hanchor hD
  let g := S.base.metric
  let K := intervalHeatKernel g hinterval hflow.metric_local_extension
  let T := U i₀
  let θ := x.1.2.2.1
  let L := x.1.2.2.2
  let s := T - L
  let dtime := T - θ
  let u := fun k => kernelPotentialDifference g K T (U k) 1 (p i₀) (p k)
  let ν := fun t => conjugateKernelMeasure g K T (p i₀) t
  let P := fun i j t x => (g t).inner x
    (gradFun (g t) (u i t) x) (gradFun (g t) (u j t) x)
  let q := fun i j => (∫ t in s..dtime, ∫ x, P i j t x ∂ν t) / (L - θ)
  have hθ : 0 < θ := x.2.1.1
  have hθL : θ ≤ L := x.2.2
  have hsd : s ≤ dtime := sub_le_sub_left hθL T
  have hdT : dtime < T := sub_lt_self T hθ
  have hsT : s < T := hsd.trans_lt hdT
  have hsJ : s ∈ J.carrier := hbase.1 ⟨le_rfl, hsd⟩
  have hUJ (i : ι) : U i ∈ J.carrier :=
    (h i).time_domain ⟨(sub_lt_self (U i)
      (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))).le,
      le_rfl⟩
  have hslab (i : ι) : Icc s (U i) ⊆ J.carrier := hinterval.out hsJ (hUJ i)
  have hKs (i : ι) : IsEvolvingHeatKernel g s (U i) K :=
    isEvolvingHeatKernelOn_intervalHeatKernel g hinterval hflow.metric_local_extension
      s (U i) (hsT.trans_le (horder i)) (hslab i)
  have hKbase : IsEvolvingHeatKernel g s T K := hKs i₀
  have hg : MetricFamilyLocallySmoothOn g s T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension (hslab i₀)
  have htime : Icc s dtime ⊆ Icc s T :=
    fun t ht => ⟨ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hu (i : ι) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s dtime ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn (hKs i) (horder i) le_rfl 1 (p i₀) (p i)).mono
      (prod_mono (fun t ht => ⟨ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le (horder i))⟩)
        Subset.rfl)
  refine ⟨hbase.1, ?_⟩
  change ∀ i j,
    IntegrableOn (fun t => ∫ x, P i j t x ∂ν t) (Icc s dtime) ∧
    IntegrableOn (fun t => ∫ x, |P i j t x - q i j| ∂ν t) (Icc s dtime) ∧
      ENNReal.ofReal (∫ t in s..dtime, ∫ x, |P i j t x - q i j| ∂ν t) ≤
        Ψ (x, ⟨δ, (h i₀).epsilon_pos⟩)
  intro i j
  have hPc : ContinuousOn (Function.uncurry (P i j)) (Icc s dtime ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hmetric (u i) (u j) (hu i) (hu j)).continuousOn
  have hEc : ContinuousOn (Function.uncurry (fun t x => |P i j t x - q i j|))
      (Icc s dtime ×ˢ univ) := (hPc.sub continuousOn_const).abs
  have hPi := (hKbase.continuousOn_conjugate_moving_integral hg hsT le_rfl (p i₀)
    htime (P i j) hPc).integrableOn_Icc (μ := volume)
  have hEi := (hKbase.continuousOn_conjugate_moving_integral hg hsT le_rfl (p i₀)
    htime (fun t x => |P i j t x - q i j|) hEc).integrableOn_Icc (μ := volume)
  refine ⟨hPi, hEi, ?_⟩
  apply hmajor x ⟨δ, (h i₀).epsilon_pos⟩
  intro acc hacc
  have hh := hfamily x (half acc) (I := I) hdim S hinterval hregular hflow U p i₀
    h horder hgap hacc hanchor hD
  obtain ⟨qc, hqc⟩ := hh.2
  have happrox : (∫ t in s..dtime, ∫ x, |P i j t x - qc i j| ∂ν t) ≤ acc.1 / 2 :=
    (hqc i j).2.2.2
  apply ENNReal.ofReal_le_ofReal
  rcases hsd.eq_or_lt with heq | hlt
  · rw [heq, intervalIntegral.integral_same]
    exact acc.2.le
  · have hmean := moving_integral_error_about_subband_mean_le hKbase hg
      (s := s) (d := dtime) le_rfl le_rfl hlt le_rfl hdT le_rfl (p i₀) (P i j) hPc
      (qc i j)
    have hlen : dtime - s = L - θ := by dsimp only [dtime, s]; ring
    have hlen0 : L - θ ≠ 0 := by rw [← hlen]; exact (sub_pos.mpr hlt).ne'
    have hcal : (∫ t in s..dtime, ∫ x, |P i j t x - q i j| ∂ν t) ≤
        2 * (∫ t in s..dtime, ∫ x, |P i j t x - qc i j| ∂ν t) := by
      simpa only [hlen, div_self hlen0, one_add_one_eq_two, q] using hmean
    linarith only [hcal, happrox]

end RicciFlow.Bamler.Structure
