/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarMassPairing
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual

/-! # Forward scalar evolution with the full native mass-dual trace -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Forward heat on the actual scalar Sobolev carrier, with its physical mass
at all clocks and its full Sobolev-dual derivative and initial trace. -/
def scalarForwardMassTraceContract
    (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) : Prop :=
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let j := scalarH1ToL2 g₀
  let J := scalarL2MetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧ ∀ f₀ : L,
    ∃ (V : timeL2 X T) (u : Icc (0 : ℝ) T → L) (p : timeH1 (X →L[ℝ] ℝ) T),
      ‖V‖ ^ 2 ≤ A * ‖f₀‖ ^ 2 ∧
      (∀ b : L, Continuous (fun t => ⟪u t, b⟫_ℝ)) ∧
      u ⟨0, le_rfl, hT.le⟩ = f₀ ∧
      (fun t => u (pt t)) =ᵐ[ν] (fun t => j (V t)) ∧
      Tendsto u (𝓝 ⟨0, le_rfl, hT.le⟩) (𝓝 f₀) ∧
      Tendsto (fun t => u (pt t)) (𝓝[Icc (0 : ℝ) T] 0) (𝓝 f₀) ∧
      p.initial = (J ⟨0, le_rfl, hT.le⟩ f₀).comp j ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ b : X,
        Integrable (fun x => u (pt t) x * j b x)
          (riemannianVolumeMeasure I M (g (pt t))) ∧
        p.toFun t b = ∫ x, u (pt t) x * j b x
          ∂riemannianVolumeMeasure I M (g (pt t))) ∧
      (∀ᵐ t ∂ν, ∀ b : X,
        Integrable (fun x => metricScalarAt (g (pt t)) x * j (V t) x * j b x)
          (riemannianVolumeMeasure I M (g (pt t))) ∧
        p.deriv t b = -e (pt t) (V t) b -
          ∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x
            ∂riemannianVolumeMeasure I M (g (pt t)))

set_option maxHeartbeats 600000 in
-- The full weak-evolution tuple and moving-measure representative identities exceed the default.
open private localMass localMass_bound localMass_continuous localReaction
  localReaction_bound localReaction_continuous localReaction_pair mass_weak_continuous
  scalar_map_bound energy_bound dual_trajectory_memLp volume_ac
  weak_from_scalar_core scalar_core_ae from
  RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual in
/-- The existing forward heat construction has a full native Sobolev mass-dual
with the exact physical curvature term and initial trace. -/
theorem scalarForwardMassTrace
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {T C KS : ℝ} (hT : 0 < T)
    (hKD : Icc (0 : ℝ) T ⊆ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (hKS : 0 ≤ KS)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, |metricScalarAt (g t) x| ≤ KS) :
    scalarForwardMassTraceContract g₀ g hT hb := by
  classical
  unfold scalarForwardMassTraceContract
  intro L X ν pt j J e
  let K := Icc (0 : ℝ) T
  let : TopologicalSpace.SeparableSpace X := (exists_dense_scalarH1CountableCore g₀).1
  have hR (t : K) (x : M) : ‖metricScalarAt (g t) x * (1 : ℝ)‖ ≤ KS := by
    simpa only [mul_one, Real.norm_eq_abs] using hSc t t.property x
  let P := localMass g₀ g hb (ContinuousLinearMap.id ℝ X)
  let R := localReaction g₀ g hb (fun _ => (1 : ℝ)) continuous_const hR
  let Q := fun t : K => e t + R t
  let N := 1 + Real.sqrt (C ^ Module.finrank ℝ E) +
    |Real.sqrt (C ^ Module.finrank ℝ E) * C| +
    Real.sqrt (C ^ Module.finrank ℝ E) * KS
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hPb (t : K) : ‖P t‖ ≤ N := by
    have h := localMass_bound g₀ g hb (ContinuousLinearMap.id ℝ X) t
    have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)
    have hroot := Real.sqrt_nonneg (C ^ Module.finrank ℝ E)
    calc
      ‖P t‖ ≤ Real.sqrt (C ^ Module.finrank ℝ E) * 1 :=
        h.trans (mul_le_mul_of_nonneg_left hid hroot)
      _ ≤ N := by dsimp [N]; nlinarith [abs_nonneg (Real.sqrt (C ^ Module.finrank ℝ E) * C)]
  have hQb (t : K) : ‖Q t‖ ≤ N := by
    calc
      ‖Q t‖ ≤ ‖e t‖ + ‖R t‖ := norm_add_le _ _
      _ ≤ |Real.sqrt (C ^ Module.finrank ℝ E) * C| +
          Real.sqrt (C ^ Module.finrank ℝ E) * KS := add_le_add
        (energy_bound g₀ g hb t) (localReaction_bound g₀ g hb _ continuous_const hKS hR t)
      _ ≤ N := by dsimp [N]; linarith [Real.sqrt_nonneg (C ^ Module.finrank ℝ E)]
  have hPc (f : L) (b : X) : Continuous (fun t => P t f b) :=
    localMass_continuous g₀ g hb hg hKD (ContinuousLinearMap.id ℝ X) f b
  have hQc (a b : X) : Continuous (fun t => Q t a b) :=
    ((scalarMetricFamilyForms_continuous g₀ hg hKD hb).2.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))).add
      (localReaction_continuous g₀ g hb hg hKD _ continuous_const hR a b)
  have hPpair (t : K) (f : L) (b : X) :
      Integrable (fun x => f x * j b x) (riemannianVolumeMeasure I M (g t)) ∧
      P t f b = ∫ x, f x * j b x ∂riemannianVolumeMeasure I M (g t) := by
    exact ⟨(scalarMetricMassEquiv_pair g₀ g hb t f (j b)).1,
      (scalarMetricMassEquiv_pair g₀ g hb t f (j b)).2.1⟩
  have hRpair (t : K) (a b : X) :
      Integrable (fun x => metricScalarAt (g t) x * j a x * j b x)
        (riemannianVolumeMeasure I M (g t)) ∧
      R t a b = ∫ x, metricScalarAt (g t) x * j a x * j b x
        ∂riemannianVolumeMeasure I M (g t) := by
    simpa only [mul_one] using localReaction_pair g₀ g hb _ continuous_const hR t a b
  obtain ⟨A, hA, hall⟩ := scalarWeakEvolution g₀ hg hT hKD hb hpde KS hKS
    (fun t ht x => (abs_le.mp (hSc t ht x)).1)
  refine ⟨A, hA, ?_⟩
  intro f₀
  obtain ⟨V, u, hV, huc, hu0, hae, _hum, ht0, htw,
    _hload, _hloadpos, _hbar, _hbar0, _hub, htests⟩ :=
    hall f₀ (0 : timeL2 L T)
  clear hall
  let p := fun t : K => P t (u t)
  let d := fun r => -Q (pt r) (V r)
  have hpc (b : X) : Continuous (fun t => p t b) :=
    mass_weak_continuous g₀ g hb hg hKD u huc (j b)
  obtain ⟨hp, hd0, _hpb, _hdb⟩ := dual_trajectory_memLp hT.le j (scalar_map_bound g₀)
    P Q hPc hQc hN hPb hQb (0 : timeL2 L T) V u hae
  have hd : MemLp d 2 ν := by
    apply (memLp_congr_ae ?_).mp hd0
    filter_upwards [Lp.coeFn_zero L 2 ν] with t ht
    change P (pt t) ((0 : timeL2 L T) t) - Q (pt t) (V t) = d t
    rw [ht]
    simp only [Pi.zero_apply, map_zero, zero_sub]
    rfl
  have hdval (r : ℝ) (b : X) : d r b = -e (pt r) (V r) b -
      ∫ x, metricScalarAt (g (pt r)) x * j (V r) x * j b x
        ∂riemannianVolumeMeasure I M (g (pt r)) := by
    change -(e (pt r) (V r) b + R (pt r) (V r) b) = _
    rw [(hRpair (pt r) (V r) b).2]
    ring
  have hw := weak_from_scalar_core g₀ (fun r => p (pt r)) d hp hd (by
    intro ψ hψ hψc b η hη _hηc hηs
    obtain ⟨hsp, _hinit, _hmP, _hiP, _hiE, _hiR, _hiL, _hir,
      _hac, _hc, _h0, _hftc, _hder, _hinc, htest⟩ := htests ψ hψ hψc
    have hzero : η 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => (hηs ht).1.false)
    have hterm : η T = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => (hηs ht).2.false)
    have he := (htest η (hη.of_le (by norm_cast))).2
    simp only [hzero, hterm, zero_mul, sub_self] at he
    have hphys (r : ℝ) : p (pt r) b =
        ∫ x, u (pt r) x * ψ x ∂riemannianVolumeMeasure I M (g (pt r)) := by
      rw [(hPpair (pt r) (u (pt r)) b).2]
      apply integral_congr_ae
      filter_upwards [scalar_core_ae g₀ g (pt r) ψ hψ hψc] with x hx
      rw [hx]
    have hrhs (r : ℝ) : d r b =
        -(∫ x, (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r))
            (scalarH1MetricEquiv g₀ (g (pt r)) (hb (pt r) (pt r).property) (V r)) x)
          (DifferentialGeometry.Geometry.Operator.gradFun (g (pt r)) ψ x)
          ∂riemannianVolumeMeasure I M (g (pt r))) -
        ∫ x, metricScalarAt (g (pt r)) x * j (V r) x * ψ x
          ∂riemannianVolumeMeasure I M (g (pt r)) := by
      rw [hdval, (hsp r).2.2.2.2]
      congr 1
      apply integral_congr_ae
      filter_upwards [scalar_core_ae g₀ g (pt r) ψ hψ hψc] with x hx
      rw [hx]
    change (∫ r, deriv η r * p (pt r) b + η r * d r b ∂ν) = 0
    rw [← he]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero L 2 ν] with r hr
    rw [hphys, hrhs]
    have hload : (∫ x, (0 : timeL2 L T) r x * ψ x
        ∂riemannianVolumeMeasure I M (g (pt r))) = 0 := by
      change (0 : timeL2 L T) r = 0 at hr
      rw [hr]
      apply integral_eq_zero_of_ae
      filter_upwards [(volume_ac g₀ g (pt r)).ae_eq
        (Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g₀))] with x hx
      rw [hx]
      exact zero_mul _
    dsimp only [pt, j, L, timeL2, timeMeasure] at hload ⊢
    rw [hload, zero_sub])
  obtain ⟨w, hwae, hwd⟩ := exists_timeH1_dual_of_weak_deriv hT hp hd hw
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : w.toFun t = p (pt t) := by
    ext b
    have he : (fun r => w.toFun r b) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
        (fun r => p (pt r) b) :=
      hwae.symm.mono (fun r hr => congrArg (fun z : X →L[ℝ] ℝ => z b) hr)
    exact Measure.eqOn_Icc_of_ae_eq volume hT.ne he
      ((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp_continuousOn w.continuousOn_toFun)
      ((hpc b).comp continuous_projIcc).continuousOn ht
  refine ⟨V, u, w, ?_, huc, hu0, hae, ht0, htw, ?_, ?_, ?_⟩
  · apply hV.trans
    change A * (‖f₀‖ ^ 2 + ‖(0 : timeL2 L T)‖ ^ 2) ≤ A * ‖f₀‖ ^ 2
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, le_refl]
  · ext b
    rw [← w.toFun_zero, hw 0 ⟨le_rfl, hT.le⟩]
    have hpt0 : pt 0 = ⟨0, le_rfl, hT.le⟩ := projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩
    change P (pt 0) (u (pt 0)) b = J ⟨0, le_rfl, hT.le⟩ f₀ (j b)
    rw [hpt0, hu0, (hPpair _ _ _).2, (scalarL2MetricFamilyMass_pair g₀ g hb _ f₀ (j b)).2]
  · intro t ht b
    exact ⟨(hPpair (pt t) (u (pt t)) b).1,
      (congrArg (fun z : X →L[ℝ] ℝ => z b) (hw t ht)).trans
        (hPpair (pt t) (u (pt t)) b).2⟩
  · filter_upwards [hwd] with t ht b
    refine ⟨(hRpair (pt t) (V t) b).1, ?_⟩
    rw [ht]
    exact hdval t b


end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

/-- Native forward heat uses the original clock c-T+t and the same reference
metric at c as the selected backward family. -/
def nativeForwardMassTraceContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  scalarForwardMassTraceContract (S.family.metric c)
    (fun t => S.family.metric (c - T + t)) hT
    (fun t ht => F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩)

/-- Original proper-slab Ricci flow data construct the chronological forward
heat mass-dual on the same reference carrier as the backward family. -/
theorem native_forward_mass_trace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) :
    nativeForwardMassTraceContract S hT F := by
  unfold nativeForwardMassTraceContract
  let Sf := S.timeShift (c - T)
  have hSf : IsSolutionOn Sf := isSolutionOn_timeShift hS (c - T)
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : c - T + t ∈ D.regular :=
    hKD ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  have hgf : Sf.family.metric = fun t => S.family.metric (c - T + t) := by
    funext t
    exact congrArg S.family.metric (add_comm t (c - T))
  have hg : MetricFamilySmoothOn (D.timeShift (c - T))
      (fun t => S.family.metric (c - T + t)) := hgf ▸ hSf.smoothMetric
  have hsub : Icc (0 : ℝ) T ⊆ (D.timeShift (c - T)).regular := by
    intro t ht
    change t + (c - T) ∈ D.regular
    simpa only [add_comm t (c - T)] using hreg t ht
  apply scalarForwardMassTrace (S.family.metric c) hg hT hsub
    (fun t ht => F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩) ?_
    (zero_le_one.trans F.curvatureConstant_ge_one)
    (fun t ht => F.scalarBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩)
  intro t ht x v w
  have hd := metricDerivAt Sf hSf ⟨t, hsub ht⟩ x v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, Sf, SolutionOn.timeShift_family_metric,
    SolutionOn.timeShift_base, SolutionFamily.timeShift_metric,
    SolutionOn.family_metric, add_comm] using hd


end DifferentialGeometry.PDE.RicciFlow
end
