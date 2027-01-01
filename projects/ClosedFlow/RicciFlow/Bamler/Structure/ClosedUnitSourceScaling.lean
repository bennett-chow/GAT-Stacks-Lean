/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitSplitStaticReduction
import RicciFlow.Analysis.Heat.Evolving.KernelScaling
import RicciFlow.Bamler.Entropy.ParabolicScaling
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Bamler.Structure.AlmostStaticUnitRescaling
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource

/-! # Canonical parabolic normalization of an actual closed source row

The entire original carrier is retained. The manifold and pole are unchanged,
the original supplied kernel is literally rescaled, and the comparison record
includes the actual radius and one-pole density laws. Local metric extension on
the supplied kernel slab is explicit; it follows on a regular compact slab.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

/-- The canonical rescaled original source with physical pole time zero. -/
def ClosedUnitRicciSource.parabolicAtPole (X : ClosedUnitRicciSource.{u} E)
    (c : ℝ) (hc : 0 < c) (hT : X.time ∈ X.domain.carrier)
    (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time) :
    ClosedUnitRicciSource.{u} E where
  domain := parabolicInterval X.domain X.time c hT
  data := X.data.parabolicAt X.data.basepoint X.time c hc hT
  compact := X.compact
  connected := X.connected
  interval := parabolicInterval_ordConnected X.interval X.time c hc hT
  regular := parabolicInterval_interior_subset_regular X.regular X.time c hc hT
  kernel := rescaledKernel (Module.finrank ℝ E) X.kernel c X.time
  kernelStart := c * (X.kernelStart - X.time)
  time := 0
  isKernel := by
    dsimp only [PointedFlowData.parabolicAt]
    change IsEvolvingHeatKernel (rescaledMetricFamily X.data.S.base.metric c hc X.time)
      (c * (X.kernelStart - X.time)) 0
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time)
    simpa only [sub_self, mul_zero] using X.isKernel.rescaled hab hg hc X.time

/-- Unit pointed entropy of the canonical rescaled source, with the original
reference time identified by the exact affine clock equation. -/
theorem ClosedUnitRicciSource.parabolicAtPole_entropy_eq (X : ClosedUnitRicciSource.{u} E)
    (c : ℝ) (hc : 0 < c) (hT : X.time ∈ X.domain.carrier)
    (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    {s : ℝ} (has : X.kernelStart ≤ s) (hst : s < X.time)
    (hclock : c * (s - X.time) = -1) :
    (X.parabolicAtPole c hc hT hab hg).entropy =
      RicciFlow.Bamler.Entropy.pointedNashEntropy X.data.S.base.metric X.kernel s X.time
        X.data.basepoint := by
  have he := RicciFlow.Bamler.Entropy.pointedNashEntropy_parabolic_rescale X.isKernel
    has hst le_rfl c hc X.time X.data.basepoint
  simp only [hclock, sub_self, mul_zero] at he
  change RicciFlow.Bamler.Entropy.pointedNashEntropy
    (rescaledMetricFamily X.data.S.base.metric c hc X.time)
    (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) (0 - 1) 0 X.data.basepoint = _
  simpa only [zero_sub] using he

/-- Actual strong splitting at physical radius r gives unit splitting of the
canonical source when the rescaled radius is exactly one. -/
theorem ClosedUnitRicciSource.parabolicAtPole_oneSplit (X : ClosedUnitRicciSource.{u} E)
    (c : ℝ) (hc : 0 < c) (hT : X.time ∈ X.domain.carrier)
    (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    {ε r : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hscale : Real.sqrt c * r = 1)
    (hsplit : IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint 1) :
    (X.parabolicAtPole c hc hT hab hg).oneSplit ε := by
  change IsStronglySplit (rescaledMetricFamily X.data.S.base.metric c hc X.time)
    (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 ε 1 X.data.basepoint 1
  simpa only [sub_self, mul_zero, hscale] using hsplit.rescaled hc X.time hε hr

/-- Literal almost staticity at r≤1 transports to unit radius on the actual
canonical rescaling c=r⁻², including its signed scalar-mean field. -/
theorem ClosedUnitRicciSource.parabolicAtPole_almostStatic (X : ClosedUnitRicciSource.{u} E)
    (c : ℝ) (hc : 0 < c) (hT : X.time ∈ X.domain.carrier)
    (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    {ε r : ℝ} (hr : r ≤ 1) (hscale : c = r⁻¹ ^ 2)
    (hstatic : IsAlmostStatic X.data.S X.kernel X.time ε r X.data.basepoint) :
    (X.parabolicAtPole c hc hT hab hg).almostStatic ε := by
  change IsAlmostStatic (parabolicSolution X.data.S X.time c hc hT)
    (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 ε 1 X.data.basepoint
  subst c
  simpa only [sub_self, mul_zero] using hstatic.rescaled_unit_of_radius_le_one hr X.time hT

/-- All fields of the actual source comparison are derived for the canonical
parabolic construction, including the one-pole kernel law. -/
def ClosedUnitRicciSource.parabolicAtPoleComparison
    (X : ClosedUnitRicciSource.{u} E) (c : ℝ) (hc : 0 < c) (hT : X.time ∈ X.domain.carrier)
    (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time) :
    ParabolicCoverComparison X (X.parabolicAtPole c hc hT hab hg) := by
  dsimp only [ClosedUnitRicciSource.parabolicAtPole, PointedFlowData.parabolicAt]
  exact {
  scale := c
  scale_pos := hc
  cover := id
  covering := isLocalHomeomorph_iff_isCoveringMap.mp
    (Diffeomorph.refl 𝓘(ℝ, E) X.data.M ∞).isLocalDiffeomorph.isLocalHomeomorph
  surjective := Function.surjective_id
  localDiffeomorph := (Diffeomorph.refl 𝓘(ℝ, E) X.data.M ∞).isLocalDiffeomorph
  fibers := by intro x; simp
  pole := rfl
  time_domain := by
    ext t
    change (X.time + (t - 0) / c ∈ X.domain.carrier) ↔
      X.time + t / c ∈ X.domain.carrier
    rw [sub_zero]
  kernel_start := by
    change X.time + (c * (X.kernelStart - X.time) - 0) / c = X.kernelStart
    rw [sub_zero, mul_div_cancel_left₀ _ hc.ne']
    ring
  metric := by
    intro t _ y v w
    change (scaleMetric c hc (X.data.S.base.metric (X.time + t / c))).inner y v w = _
    simp only [sub_zero, id_eq, mfderiv_id, ContinuousLinearMap.id_apply, scaleMetric_inner]
  radius := by
    change curvatureRadius (parabolicSolution X.data.S X.time c hc hT)
      X.data.basepoint 0 = ENNReal.ofReal (Real.sqrt c) * curvatureRadius X.data.S
          X.data.basepoint X.time
    rw [curvatureRadius_parabolicSolution, parabolicTime_zero]
  kernel_lift_law := by
    refine Or.inl ⟨Function.injective_id, ?_⟩
    intro s _ y
    simp only [rescaledKernel, zero_div, add_zero, sub_zero, id_eq] }

/-- The identity comparison on one actual source, without changing its physical
pole time or the supplied kernel. -/
def ParabolicCoverComparison.refl (X : ClosedUnitRicciSource.{u} E) :
    ParabolicCoverComparison X X := by
  have hclock (r : ℝ) : X.time + (r - X.time) / 1 = r := by ring
  exact {
    scale := 1
    scale_pos := zero_lt_one
    cover := id
    covering := isLocalHomeomorph_iff_isCoveringMap.mp
      (Diffeomorph.refl 𝓘(ℝ, E) X.data.M ∞).isLocalDiffeomorph.isLocalHomeomorph
    surjective := Function.surjective_id
    localDiffeomorph := (Diffeomorph.refl 𝓘(ℝ, E) X.data.M ∞).isLocalDiffeomorph
    fibers := by intro x; simp
    pole := rfl
    time_domain := by
      ext t
      change (X.time + (t - X.time) / 1 ∈ X.domain.carrier) ↔ t ∈ X.domain.carrier
      rw [hclock]
    kernel_start := hclock X.kernelStart
    metric := by intro r _ y v w; simp only [hclock, one_mul, id_eq, mfderiv_id,
      ContinuousLinearMap.id_apply]
    radius := by simp only [Real.sqrt_one, ENNReal.ofReal_one, one_mul]
    kernel_lift_law := Or.inl ⟨Function.injective_id,
      fun s _ y => by simp only [Real.one_rpow, one_mul, id_eq, hclock]⟩ }

/-- Canonically rescale the target of a proved unscaled actual cover comparison.
The SAME cover map and its degree bound are retained; both kernel branches are
proved for the literal rescaled density, with the correct dimensional factor. -/
def ParabolicCoverComparison.parabolicTargetOfScaleOne
    {X Y : ClosedUnitRicciSource.{u} E} (P : ParabolicCoverComparison X Y) (hP : P.scale = 1)
    (c : ℝ) (hc : 0 < c) (hT : Y.time ∈ Y.domain.carrier)
    (hab : Y.kernelStart < Y.time)
    (hg : MetricFamilyLocallySmoothOn Y.data.S.base.metric Y.kernelStart Y.time) :
    ParabolicCoverComparison X (Y.parabolicAtPole c hc hT hab hg) := by
  dsimp only [ClosedUnitRicciSource.parabolicAtPole, PointedFlowData.parabolicAt]
  have hclock (r : ℝ) : X.time + ((Y.time + r / c) - Y.time) / 1 = X.time + r / c := by ring
  have hband {s : ℝ} (hs : s ∈ Ico (c * (Y.kernelStart - Y.time)) 0) :
      Y.time + s / c ∈ Ico Y.kernelStart Y.time := by
    constructor
    · have hh : Y.kernelStart - Y.time ≤ s / c :=
        (le_div_iff₀ hc).mpr (by nlinarith only [hs.1])
      linarith only [hh]
    · exact add_lt_of_neg_right Y.time (div_neg_of_neg_of_pos hs.2 hc)
  refine {
    scale := c
    scale_pos := hc
    cover := P.cover
    covering := P.covering
    surjective := P.surjective
    localDiffeomorph := P.localDiffeomorph
    fibers := P.fibers
    pole := P.pole
    time_domain := ?_
    kernel_start := ?_
    metric := ?_
    radius := ?_
    kernel_lift_law := ?_ }
  · ext r
    change (X.time + (r - 0) / c ∈ X.domain.carrier) ↔ (Y.time + r / c ∈ Y.domain.carrier)
    rw [sub_zero]
    have hh := Set.ext_iff.mp P.time_domain (Y.time + r / c)
    simpa only [mem_preimage, hP, hclock] using hh
  · change X.time + (c * (Y.kernelStart - Y.time) - 0) / c = X.kernelStart
    have hh := P.kernel_start
    rw [hP, div_one] at hh
    simpa only [sub_zero, mul_div_cancel_left₀ _ hc.ne'] using hh
  · intro r hr y v w
    have hrY : Y.time + r / c ∈ Y.domain.carrier := hr
    have hh := P.metric (Y.time + r / c) hrY y v w
    rw [hP, one_mul, hclock] at hh
    simp only [sub_zero]
    change (scaleMetric c hc (Y.data.S.base.metric (Y.time + r / c))).inner y v w =
      c * (X.data.S.base.metric (X.time + r / c)).inner (P.cover y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) P.cover y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) P.cover y w)
    rw [scaleMetric_inner, hh]
  · change curvatureRadius (parabolicSolution Y.data.S Y.time c hc hT)
      Y.data.basepoint 0 = ENNReal.ofReal (Real.sqrt c) * X.radius
    rw [curvatureRadius_parabolicSolution, parabolicTime_zero]
    change ENNReal.ofReal (Real.sqrt c) * Y.radius = _
    rw [P.radius, hP, Real.sqrt_one, ENNReal.ofReal_one, one_mul]
  · rcases P.kernel_lift_law with ⟨hinj, hkernel⟩ | ⟨p', hne, hproj, hkernel⟩
    · refine Or.inl ⟨hinj, ?_⟩
      intro s hs y
      have hh := hkernel (Y.time + s / c) (hband hs) y
      rw [hP, Real.one_rpow, one_mul, hclock] at hh
      change c ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Y.kernel Y.data.basepoint (Y.time + 0 / c) y (Y.time + s / c) = _
      simpa only [zero_div, add_zero, sub_zero] using
        congrArg (fun v : ℝ => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v) hh
    · refine Or.inr ⟨p', hne, hproj, ?_⟩
      intro s hs y
      have hh := hkernel (Y.time + s / c) (hband hs) y
      rw [hP, Real.one_rpow, one_mul, hclock] at hh
      change c ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Y.kernel Y.data.basepoint (Y.time + 0 / c) y (Y.time + s / c) +
        c ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Y.kernel p' (Y.time + 0 / c) y (Y.time + s / c) = _
      simpa only [zero_div, add_zero, sub_zero, mul_add] using
        congrArg (fun v : ℝ => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v) hh

end RicciFlow.Bamler.Structure
