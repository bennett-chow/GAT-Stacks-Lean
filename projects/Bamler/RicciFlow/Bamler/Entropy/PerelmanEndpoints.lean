/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Perelman
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityContinuity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DissipationContinuity
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit

/-! # Perelman identities within closed physical time intervals

For actual smooth positive conjugate densities, every derivative at a physical
endpoint is taken within the stated positive-scale interval. The reference time
is arbitrary. No evolution equation beyond that interval is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Calculus.SmoothExtension
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- W dissipation within a closed positive-scale interval. Smoothness is required
only on that physical interval, and the reference time may be arbitrary. -/
theorem densityWEntropy_hasDerivWithinAt_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc δ L ×ˢ univ))
    (hpos : ∀ r ∈ Icc δ L, ∀ x, 0 < u r x)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc δ L ×ˢ univ))
    (hflow : ∀ r ∈ Ioo δ L, T - r ∈ D.regular)
    (hcarrier : ∀ r ∈ Icc δ L, T - r ∈ D.carrier)
    {s : ℝ} (hs : s ∈ Icc δ L) :
    let g := S.family.metric (T - s)
    let f := perelmanPotential (Module.finrank ℝ E) s (u s)
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E)
      (lt_of_lt_of_le hδ hs.1) (hu.sliceSmooth s hs) (hpos s hs)
    HasDerivWithinAt (fun r => densityWEntropy (S.family.metric (T - r)) r (u r))
      (-2 * s * (∫ x, u s x * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
          (1 / (2 * s)) • metricTensor0S g x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) (Icc δ L) s := by
  classical
  dsimp only
  let g := fun r => S.family.metric (T - r)
  have htime : Icc δ L ⊆ Ioi (0 : ℝ) := fun _ hr => lt_of_lt_of_le hδ hr.1
  let f : ℝ → C^∞⟮I, M; ℝ⟯ := fun r => if hr : r ∈ Icc δ L then
    ⟨perelmanPotential (Module.finrank ℝ E) r (u r),
      perelmanPotential_contMDiff (Module.finrank ℝ E) (htime hr)
        (hu.sliceSmooth r hr) (hpos r hr)⟩ else 0
  have hfe (r : ℝ) (hr : r ∈ Icc δ L) : f r =
      ⟨perelmanPotential (Module.finrank ℝ E) r (u r),
        perelmanPotential_contMDiff (Module.finrank ℝ E) (htime hr)
          (hu.sliceSmooth r hr) (hpos r hr)⟩ := by
    exact dite_eq_left hr
  have hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (Icc δ L ×ˢ univ) := by
    apply (contMDiffOn_perelmanPotential (Module.finrank ℝ E) huj
      (fun p hp => htime hp.1) (fun p hp => hpos p.1 hp.1 p.2)).congr
    intro p hp
    exact congrArg (fun q : C^∞⟮I, M; ℝ⟯ => q p.2) (hfe p.1 hp.1)
  have hmetric := hS.smoothMetric.metricTensor_cont.comp_time
    (continuous_const.sub continuous_id) hcarrier
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc δ L)
      (fun r x => metricRicciAt (g r) x) := by
    have hh := hS.ricciCont.comp_time (continuous_const.sub continuous_id) hcarrier
    simpa only [g, SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family, Pi.sub_apply, id_eq] using hh
  have hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2)
      (Icc δ L ×ˢ univ) := by
    have hc : ContinuousOn (fun p : ℝ × M => S.scalar (T - p.1) p.2)
        (Icc δ L ×ˢ univ) := hS.scalarCont.comp
      (f := fun p : ℝ × M => (T - p.1, p.2))
      ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
      (fun p hp => ⟨hcarrier p.1 hp.1, mem_univ _⟩)
    simpa only [g, SolutionOn.scalar, SolutionOn.family, SolutionFamily.scalar,
      metricScalarAt] using hc
  have hW := densityWEntropy_continuousOn g hg u huj htime hpos hR
  have hsq := integral_ricciHessian_shift_continuousOn g (uniqueDiffOn_Icc hδL)
    hg hmetric hRic f hf u huj.continuousOn (fun r => 1 / (2 * r))
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun r hr => mul_ne_zero (by norm_num) (htime hr).ne'))
  let Q := fun r => -2 * r * (∫ x, u r x * normSq0S (g r) x 2
    (metricRicciAt (g r) x +
      hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (f r) (f r).contMDiff x -
        (1 / (2 * r)) • metricTensor0S (g r) x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g r))
  have hQ : ContinuousOn Q (Icc δ L) :=
    (continuousOn_const.mul continuousOn_id).mul hsq
  have hd : ∀ r ∈ Ioo δ L,
      HasDerivAt (fun r => densityWEntropy (g r) r (u r)) (Q r) r := by
    intro r hr
    have hrcc : r ∈ Icc δ L := ⟨hr.1.le, hr.2.le⟩
    have hh := densityWEntropy_hasDerivAt S hS T u hu
      (fun q hq => hpos q ⟨hq.1.1.le, hq.1.2.le⟩)
      hr (htime hrcc) (hflow r hr)
    dsimp only [Q]
    rw [hfe r hrcc]
    exact hh
  have hh := hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hW hQ hd hs
  dsimp only [Q] at hh
  rw [hfe s hs] at hh
  exact hh

/-- Nash differentiation within a closed positive-scale interval for any
smooth positive conjugate probability density. -/
theorem densityNashEntropy_hasDerivWithinAt_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc δ L ×ˢ univ))
    (hpos : ∀ r ∈ Icc δ L, ∀ x, 0 < u r x)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc δ L ×ˢ univ))
    (hflow : ∀ r ∈ Ioo δ L, T - r ∈ D.regular)
    (hcarrier : ∀ r ∈ Icc δ L, T - r ∈ D.carrier)
    (hmass : ∀ r ∈ Icc δ L, (∫ x, u r x ∂riemannianVolumeMeasure
      (I := I) (M := M) (S.family.metric (T - r))) = 1)
    {s : ℝ} (hs : s ∈ Icc δ L) :
    HasDerivWithinAt (fun r => densityNashEntropy (S.family.metric (T - r)) r (u r))
      (densityPerelmanEnergy (S.family.metric (T - s)) s (u s) -
        (Module.finrank ℝ E : ℝ) / (2 * s)) (Icc δ L) s := by
  let g := fun r => S.family.metric (T - r)
  have htime : Icc δ L ⊆ Ioi (0 : ℝ) := fun _ hr => lt_of_lt_of_le hδ hr.1
  have hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2)
      (Icc δ L ×ˢ univ) := by
    have hc : ContinuousOn (fun p : ℝ × M => S.scalar (T - p.1) p.2)
        (Icc δ L ×ˢ univ) := hS.scalarCont.comp
      (f := fun p : ℝ × M => (T - p.1, p.2))
      ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
      (fun p hp => ⟨hcarrier p.1 hp.1, mem_univ _⟩)
    simpa only [g, SolutionOn.scalar, SolutionOn.family, SolutionFamily.scalar,
      metricScalarAt] using hc
  have hN := densityNashEntropy_continuousOn g hg u huj htime hpos
  have hA := densityPerelmanEnergy_continuousOn g hg u huj htime hpos hR
  have hAc : ContinuousOn (fun r => densityPerelmanEnergy (g r) r (u r) -
      (Module.finrank ℝ E : ℝ) / (2 * r)) (Icc δ L) :=
    hA.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun r hr => mul_ne_zero (by norm_num) (htime hr).ne'))
  apply hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hN hAc _ hs
  intro r hr
  exact densityNashEntropy_hasDerivAt S hS T u hu
    (fun q hq => hpos q ⟨hq.1.1.le, hq.1.2.le⟩) hr
    (lt_of_lt_of_le hδ hr.1.le) (hflow r hr) (hmass r ⟨hr.1.le, hr.2.le⟩)
/-- Scale times Nash has one-sided derivative W on the physical interval. -/
theorem scale_densityNashEntropy_hasDerivWithinAt_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc δ L ×ˢ univ))
    (hpos : ∀ r ∈ Icc δ L, ∀ x, 0 < u r x)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc δ L ×ˢ univ))
    (hflow : ∀ r ∈ Ioo δ L, T - r ∈ D.regular)
    (hcarrier : ∀ r ∈ Icc δ L, T - r ∈ D.carrier)
    (hmass : ∀ r ∈ Icc δ L, (∫ x, u r x ∂riemannianVolumeMeasure
      (I := I) (M := M) (S.family.metric (T - r))) = 1)
    {s : ℝ} (hs : s ∈ Icc δ L) :
    HasDerivWithinAt (fun r => r * densityNashEntropy (S.family.metric (T - r)) r (u r))
      (densityWEntropy (S.family.metric (T - s)) s (u s)) (Icc δ L) s := by
  have hN := densityNashEntropy_hasDerivWithinAt_Icc S hS T hδ hδL u hu huj hpos
    hg hflow hcarrier hmass hs
  have hspos : 0 < s := lt_of_lt_of_le hδ hs.1
  have hW := densityWEntropy_eq (S.family.metric (T - s)) hspos
    (hu.sliceSmooth s hs) (hpos s hs) (hmass s hs)
  apply ((hasDerivWithinAt_id s (Icc δ L)).mul hN).congr_deriv
  rw [hW]
  dsimp only [id]
  field_simp [hspos.ne']
  ring

/-- F-energy dissipates by the unshifted canonical Ricci-Hessian square,
including either physical endpoint with derivatives taken within the interval. -/
theorem densityPerelmanEnergy_hasDerivWithinAt_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc δ L ×ˢ univ))
    (hpos : ∀ r ∈ Icc δ L, ∀ x, 0 < u r x)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc δ L ×ˢ univ))
    (hflow : ∀ r ∈ Ioo δ L, T - r ∈ D.regular)
    (hcarrier : ∀ r ∈ Icc δ L, T - r ∈ D.carrier)
    (hmass : ∀ r ∈ Icc δ L, (∫ x, u r x ∂riemannianVolumeMeasure
      (I := I) (M := M) (S.family.metric (T - r))) = 1)
    {s : ℝ} (hs : s ∈ Icc δ L) :
    let g := S.family.metric (T - s)
    let f := perelmanPotential (Module.finrank ℝ E) s (u s)
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E)
      (lt_of_lt_of_le hδ hs.1) (hu.sliceSmooth s hs) (hpos s hs)
    HasDerivWithinAt (fun r => densityPerelmanEnergy (S.family.metric (T - r)) r (u r))
      (-2 * (∫ x, u s x * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) (Icc δ L) s := by
  dsimp only
  have hspos : 0 < s := lt_of_lt_of_le hδ hs.1
  let n := Module.finrank ℝ E
  have hN := densityNashEntropy_hasDerivWithinAt_Icc S hS T hδ hδL u hu huj hpos
    hg hflow hcarrier hmass hs
  have hW := densityWEntropy_hasDerivWithinAt_Icc S hS T hδ hδL u hu huj hpos
    hg hflow hcarrier hs
  dsimp only at hW
  have hEq := densityWEntropy_eq (S.family.metric (T - s)) hspos
    (hu.sliceSmooth s hs) (hpos s hs) (hmass s hs)
  have hSq := integral_density_ricciHessian_shift (S.family.metric (T - s)) hspos
    (hu.sliceSmooth s hs) (hpos s hs) (1 / (2 * s))
  dsimp only at hSq
  let f := perelmanPotential (Module.finrank ℝ E) s (u s)
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hspos
    (hu.sliceSmooth s hs) (hpos s hs)
  let A := fun x => metricRicciAt (S.family.metric (T - s)) x +
    hessianSec (metricCov (S.family.metric (T - s)))
      (metricCov_smooth (S.family.metric (T - s))) f hf x
  change (∫ x, u s x * normSq0S (S.family.metric (T - s)) x 2
    (A x - (1 / (2 * s)) • metricTensor0S (S.family.metric (T - s)) x)
    ∂riemannianVolumeMeasure (I := I) (M := M) (S.family.metric (T - s))) =
      (∫ x, u s x * normSq0S (S.family.metric (T - s)) x 2 (A x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.family.metric (T - s))) -
        2 * (1 / (2 * s)) * densityPerelmanEnergy (S.family.metric (T - s)) s (u s) +
        (1 / (2 * s)) ^ 2 * (Module.finrank ℝ E : ℝ)*
          (∫ x, u s x ∂riemannianVolumeMeasure (I := I) (M := M) (S.family.metric (T - s))) at hSq
  rw [hmass s hs, mul_one] at hSq
  have hd := ((hW.sub hN).add_const ((n: ℝ) / 2)).div (hasDerivWithinAt_id s (Icc δ L)) hspos.ne'
  refine (hd.congr_deriv ?_).congr_of_mem ?_ hs
  · dsimp only [id, Pi.sub_apply]
    rw [hEq, hSq]
    dsimp only [n]
    field_simp [hspos.ne']
    ring
  · intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hδ hr.1
    have he := densityWEntropy_eq (S.family.metric (T - r)) hrpos
      (hu.sliceSmooth r hr) (hpos r hr) (hmass r hr)
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, id]
    rw [he]
    dsimp only [n]
    field_simp [hrpos.ne']
    ring


/-- The second within-interval derivative of scale times Nash is the W
square dissipation. Both derivative operators use the physical time interval. -/
theorem scale_densityNashEntropy_second_hasDerivWithinAt_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc δ L ×ˢ univ))
    (hpos : ∀ r ∈ Icc δ L, ∀ x, 0 < u r x)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc δ L ×ˢ univ))
    (hflow : ∀ r ∈ Ioo δ L, T - r ∈ D.regular)
    (hcarrier : ∀ r ∈ Icc δ L, T - r ∈ D.carrier)
    (hmass : ∀ r ∈ Icc δ L, (∫ x, u r x ∂riemannianVolumeMeasure
      (I := I) (M := M) (S.family.metric (T - r))) = 1)
    {s : ℝ} (hs : s ∈ Icc δ L) :
    let g := S.family.metric (T - s)
    let f := perelmanPotential (Module.finrank ℝ E) s (u s)
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E)
      (lt_of_lt_of_le hδ hs.1) (hu.sliceSmooth s hs) (hpos s hs)
    HasDerivWithinAt (fun r => derivWithin
      (fun q => q * densityNashEntropy (S.family.metric (T - q)) q (u q)) (Icc δ L) r)
      (-2 * s * (∫ x, u s x * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
          (1 / (2 * s)) • metricTensor0S g x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) (Icc δ L) s := by
  dsimp only
  have hW := densityWEntropy_hasDerivWithinAt_Icc S hS T hδ hδL u hu huj hpos
    hg hflow hcarrier hs
  apply hW.congr_of_mem _ hs
  intro r hr
  exact (scale_densityNashEntropy_hasDerivWithinAt_Icc S hS T hδ hδL u hu huj hpos
    hg hflow hcarrier hmass hr).derivWithin (uniqueDiffOn_Icc hδL r hr)
end DifferentialGeometry.PDE.RicciFlow.Entropy
