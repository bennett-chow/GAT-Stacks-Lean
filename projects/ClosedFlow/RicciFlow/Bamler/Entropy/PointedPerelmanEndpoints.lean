/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.Bamler.Entropy.PerelmanEndpoints
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityContinuity
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit

/-! # One-sided pointed entropy derivatives at the earliest slab time

N prime and (tau N) prime extend from the interior through actual entropy
continuity on closed positive-scale subintervals. Derivatives stay within
Ioc 0 (T-a); no Ricci flow or kernel equation beyond the slab is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Analysis.Calculus.SmoothExtension
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Actual pointed Nash differentiation on the physical positive-scale interval,
including the earliest slab endpoint with a one-sided derivative. -/
theorem pointedNashEntropy_hasDerivWithinAt_scale
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    HasDerivWithinAt (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
      (densityPerelmanEnergy (S.family.metric (T - tau)) tau
        (fun y => K x T y (T - tau)) - (Module.finrank ℝ E : ℝ) / (2 * tau))
      (Ioc 0 (T - a)) tau := by
  let J := Icc (tau / 2) (T - a)
  let g := fun r => S.family.metric (T - r)
  let u := fun r y => K x T y (T - r)
  have htaupos : 0 < tau := htau.1
  have htime : J ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le (by linarith) hr.1
  have hslab (r : ℝ) (hr : r ∈ J) : T - r ∈ Ico a T :=
    ⟨by linarith [hr.2], by have hh : 0 < r := htime hr; linarith⟩
  have hmetric : ContMDiffOn (𝓘(ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (J ×ˢ univ) := by
    exact hg.contMDiffOn.comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨⟨(hslab p.1 hp.1).1, (hslab p.1 hp.1).2.le.trans hTb⟩, mem_univ _⟩)
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ) :=
    (hK.smooth.contMDiff_earlier hTb x).comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨hslab p.1 hp.1, mem_univ _⟩)
  have hp : ∀ r ∈ J, ∀ y, 0 < u r y := fun r hr =>
    hK.positive (T - r) T (hslab r hr).1 (hslab r hr).2 hTb x
  have hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2)
      (J ×ˢ univ) := by
    have hc : ContinuousOn (fun p : ℝ × M => S.scalar (T - p.1) p.2)
        (J ×ˢ univ) := hS.scalarCont.comp
      (f := fun p : ℝ × M => (T - p.1, p.2))
      ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
      (fun p hp => ⟨hcarrier ⟨(hslab p.1 hp.1).1, (hslab p.1 hp.1).2.le⟩, mem_univ _⟩)
    simpa only [g, SolutionOn.scalar, SolutionOn.family, SolutionFamily.scalar,
      metricScalarAt] using hc
  have hN := densityNashEntropy_continuousOn g hmetric u hu htime hp
  have hA := densityPerelmanEnergy_continuousOn g hmetric u hu htime hp hR
  have hEq (r : ℝ) (hr : r ∈ J) : densityNashEntropy (g r) r (u r) =
      pointedNashEntropy S.family.metric K (T - r) T x := by
    have he := densityNashEntropy_eq_pointedNashEntropy hK
      (hslab r hr).1 (hslab r hr).2 hTb x
    simpa only [sub_sub_cancel] using he
  have hNc : ContinuousOn (fun r => pointedNashEntropy S.family.metric K (T - r) T x) J :=
    hN.congr (fun r hr => (hEq r hr).symm)
  have hAc : ContinuousOn (fun r => densityPerelmanEnergy (g r) r (u r) -
      (Module.finrank ℝ E : ℝ) / (2 * r)) J :=
    hA.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun r hr => mul_ne_zero (by norm_num) (htime hr).ne'))
  have hd : ∀ r ∈ Ioo (tau / 2) (T - a),
      HasDerivAt (fun q => pointedNashEntropy S.family.metric K (T - q) T x)
        (densityPerelmanEnergy (g r) r (u r) - (Module.finrank ℝ E : ℝ) / (2 * r)) r := by
    intro r hr
    have hrpos : 0 < r := by linarith [hr.1]
    exact pointedNashEntropy_hasDerivAt_scale S hS hK hTb ⟨hrpos, hr.2⟩
      (hflow ⟨by linarith [hr.2], by linarith [hrpos]⟩) x
  have hfinal := hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hNc hAc hd
    (show tau ∈ J from ⟨by linarith, htau.2⟩)
  apply hfinal.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show tau / 2 < tau by linarith))]
    with r hr hhalf
  exact ⟨hhalf.le, hr.2⟩
end RicciFlow.Bamler.Entropy
namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Scale times Nash differentiates to W within the physical scale interval,
including its earliest-time endpoint. -/
theorem scale_pointedNashEntropy_hasDerivWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    HasDerivWithinAt (fun r => r * pointedNashEntropy S.family.metric K (T - r) T x)
      (densityWEntropy (S.family.metric (T - tau)) tau
        (fun y => K x T y (T - tau))) (Ioc 0 (T - a)) tau := by
  have has : a ≤ T - tau := by linarith [htau.2]
  have hst : T - tau < T := by linarith [htau.1]
  have hk : ContMDiff I 𝓘(ℝ) ∞ (fun y => K x T y (T - tau)) :=
    (hK.smooth.contMDiff_spatial has hst hTb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have he := densityWEntropy_eq (S.family.metric (T - tau)) htau.1 hk
    (hK.positive (T - tau) T has hst hTb x) (hK.mass (T - tau) T has hst hTb x)
  have hn := densityNashEntropy_eq_pointedNashEntropy hK has hst hTb x
  simp only [sub_sub_cancel] at hn
  rw [hn] at he
  have hd := (hasDerivWithinAt_id tau (Ioc 0 (T - a))).mul
    (pointedNashEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier htau x)
  apply hd.congr_deriv
  rw [he]
  dsimp only [id]
  have htaupos : 0 < tau := htau.1
  field_simp [htaupos.ne']
  ring
end RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Actual W dissipation for the supplied pointed kernel, including the earliest
physical time and a pole at the terminal slab time. -/
theorem pointedWEntropy_hasDerivWithinAt_scale
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    let g := S.family.metric (T - tau)
    let f := perelmanPotential (Module.finrank ℝ E) tau (fun y => K x T y (T - tau))
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) htau.1
      ((hK.smooth.contMDiff_spatial (by linarith [htau.2])
        (by linarith [htau.1]) hTb).comp (contMDiff_const.prodMk contMDiff_id))
      (hK.positive (T - tau) T (by linarith [htau.2]) (by linarith [htau.1]) hTb x)
    HasDerivWithinAt (fun r => densityWEntropy (S.family.metric (T - r)) r
      (fun y => K x T y (T - r)))
      (-2 * tau * (∫ y, K x T y (T - tau) * normSq0S g y 2
        (metricRicciAt g y + hessianSec (metricCov g) (metricCov_smooth g) f hf y -
          (1 / (2 * tau)) • metricTensor0S g y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) (Ioc 0 (T - a)) tau := by
  dsimp only
  let J := Icc (tau / 2) (T - a)
  let g := fun r => S.family.metric (T - r)
  let u := fun r y => K x T y (T - r)
  have htaupos : 0 < tau := htau.1
  have hhalf : 0 < tau / 2 := by linarith
  have hhalfL : tau / 2 < T - a := by linarith [htau.2]
  have htime : J ⊆ Ioi (0 : ℝ) := fun _ hr => lt_of_lt_of_le hhalf hr.1
  have hslab (r : ℝ) (hr : r ∈ J) : T - r ∈ Ico a T :=
    ⟨by linarith [hr.2], by have hh : 0 < r := htime hr; linarith⟩
  have hmetric : ContMDiffOn (𝓘(ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (J ×ˢ univ) := by
    exact hg.contMDiffOn.comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨⟨(hslab p.1 hp.1).1, (hslab p.1 hp.1).2.le.trans hTb⟩, mem_univ _⟩)
  have huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ) :=
    (hK.smooth.contMDiff_earlier hTb x).comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨hslab p.1 hp.1, mem_univ _⟩)
  have hp : ∀ r ∈ J, ∀ y, 0 < u r y := fun r hr =>
    hK.positive (T - r) T (hslab r hr).1 (hslab r hr).2 hTb x
  have hreg (r : ℝ) (hr : r ∈ Ioo (tau / 2) (T - a)) : T - r ∈ D.regular :=
    hflow ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hcar (r : ℝ) (hr : r ∈ J) : T - r ∈ D.carrier :=
    hcarrier ⟨(hslab r hr).1, (hslab r hr).2.le⟩
  have hu := hK.isHeatPotOn_reverse S hS
    (Dr := RealTimeInterval.closed (tau / 2) (T - a) hhalfL.le) hTb x
    (fun _ hr => ⟨htime hr, hr.2⟩)
    (fun _ hr => ⟨lt_trans hhalf hr.1, hr.2⟩) hreg
  have hfinal := densityWEntropy_hasDerivWithinAt_Icc S hS T hhalf hhalfL u hu huj hp
    hmetric hreg hcar (show tau ∈ J from ⟨by linarith, htau.2⟩)
  apply hfinal.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show tau / 2 < tau by linarith))]
    with r hr hh
  exact ⟨hh.le, hr.2⟩
end RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Actual F-energy dissipation for the supplied pointed kernel, including the earliest
physical time and a pole at the terminal slab time. -/
theorem pointedPerelmanEnergy_hasDerivWithinAt_scale
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    let g := S.family.metric (T - tau)
    let f := perelmanPotential (Module.finrank ℝ E) tau (fun y => K x T y (T - tau))
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) htau.1
      ((hK.smooth.contMDiff_spatial (by linarith [htau.2])
        (by linarith [htau.1]) hTb).comp (contMDiff_const.prodMk contMDiff_id))
      (hK.positive (T - tau) T (by linarith [htau.2]) (by linarith [htau.1]) hTb x)
    HasDerivWithinAt (fun r => densityPerelmanEnergy (S.family.metric (T - r)) r
      (fun y => K x T y (T - r)))
      (-2 * (∫ y, K x T y (T - tau) * normSq0S g y 2
        (metricRicciAt g y + hessianSec (metricCov g) (metricCov_smooth g) f hf y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) (Ioc 0 (T - a)) tau := by
  dsimp only
  let J := Icc (tau / 2) (T - a)
  let g := fun r => S.family.metric (T - r)
  let u := fun r y => K x T y (T - r)
  have htaupos : 0 < tau := htau.1
  have hhalf : 0 < tau / 2 := by linarith
  have hhalfL : tau / 2 < T - a := by linarith [htau.2]
  have htime : J ⊆ Ioi (0 : ℝ) := fun _ hr => lt_of_lt_of_le hhalf hr.1
  have hslab (r : ℝ) (hr : r ∈ J) : T - r ∈ Ico a T :=
    ⟨by linarith [hr.2], by have hh : 0 < r := htime hr; linarith⟩
  have hmetric : ContMDiffOn (𝓘(ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (J ×ˢ univ) := by
    exact hg.contMDiffOn.comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨⟨(hslab p.1 hp.1).1, (hslab p.1 hp.1).2.le.trans hTb⟩, mem_univ _⟩)
  have huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ) :=
    (hK.smooth.contMDiff_earlier hTb x).comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨hslab p.1 hp.1, mem_univ _⟩)
  have hp : ∀ r ∈ J, ∀ y, 0 < u r y := fun r hr =>
    hK.positive (T - r) T (hslab r hr).1 (hslab r hr).2 hTb x
  have hreg (r : ℝ) (hr : r ∈ Ioo (tau / 2) (T - a)) : T - r ∈ D.regular :=
    hflow ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hcar (r : ℝ) (hr : r ∈ J) : T - r ∈ D.carrier :=
    hcarrier ⟨(hslab r hr).1, (hslab r hr).2.le⟩
  have hu := hK.isHeatPotOn_reverse S hS
    (Dr := RealTimeInterval.closed (tau / 2) (T - a) hhalfL.le) hTb x
    (fun _ hr => ⟨htime hr, hr.2⟩)
    (fun _ hr => ⟨lt_trans hhalf hr.1, hr.2⟩) hreg
  have hm : ∀ r ∈ J, (∫ y, u r y ∂riemannianVolumeMeasure
      (I := I) (M := M) (g r)) = 1 := fun r hr =>
    hK.mass (T - r) T (hslab r hr).1 (hslab r hr).2 hTb x
  have hfinal := densityPerelmanEnergy_hasDerivWithinAt_Icc S hS T hhalf hhalfL u hu huj hp
    hmetric hreg hcar hm (show tau ∈ J from ⟨by linarith, htau.2⟩)
  apply hfinal.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show tau / 2 < tau by linarith))]
    with r hr hh
  exact ⟨hh.le, hr.2⟩
end RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The second derivative of the existing pointed Nash entropy uses the same
supplied kernel and is taken twice within the physical positive-scale interval. -/
theorem scale_pointedNashEntropy_second_hasDerivWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    let g := S.family.metric (T - tau)
    let f := perelmanPotential (Module.finrank ℝ E) tau (fun y => K x T y (T - tau))
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) htau.1
      ((hK.smooth.contMDiff_spatial (by linarith [htau.2])
        (by linarith [htau.1]) hTb).comp (contMDiff_const.prodMk contMDiff_id))
      (hK.positive (T - tau) T (by linarith [htau.2]) (by linarith [htau.1]) hTb x)
    HasDerivWithinAt (fun r => derivWithin
      (fun q => q * pointedNashEntropy S.family.metric K (T - q) T x) (Ioc 0 (T - a)) r)
      (-2 * tau * (∫ y, K x T y (T - tau) * normSq0S g y 2
        (metricRicciAt g y + hessianSec (metricCov g) (metricCov_smooth g) f hf y -
          (1 / (2 * tau)) • metricTensor0S g y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) (Ioc 0 (T - a)) tau := by
  dsimp only
  have hW := pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier htau x
  apply hW.congr_of_mem _ htau
  intro r hr
  have hd := scale_pointedNashEntropy_hasDerivWithinAt S hS hK hg hTb hflow hcarrier hr x
  exact hd.derivWithin (uniqueDiffOn_Ioc 0 (T - a) r hr)
end RicciFlow.Bamler.Entropy
