module

public import GenericTypeI.Defs.Marking
public import GenericTypeI.Statements.Section14
public import GenericTypeI.Statements.Section15
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType

/-!
# Section 16 structures on the Section 14--15 interfaces

This file defines the derived quantities of Section 16 of `paper/generic-type-i.tex`
(lines 18233--27105) on top of the published interfaces of
`GenericTypeI.Defs.Marking`:

* `MarkedWitness`, carrying the initial metric `g`, its lifespan `T`, the normalized flow
  `b = g/T` on `[0,1)`, the fast terminal kernel `z`, the chart `F_s`, the material graph,
  and the linear functionals `𝓣_b, Λ_b` (`w.functionals.time`, `w.functionals.shape`);
* `ChartFunctionals` (two `ℝ`-linear maps), applied to the genuine normalized secant
  `h = (b' - b)/γ` of `lem:uniform-fast-secants`;
* `HarmonicComparisonMap`, the harmonic comparison `φ_s` of Section 15;
* `ReflectedPlaneClass` and `ModTwoClass M 2`, the mod-two class of the central plane;
* the chart metric `Q_s = e^s F_s^* g(t_s)` (`chartPullback`) and the rescaled metrics.

The derived quantities used by the Section 16 statements are:

* `sec16Time w w' γ = 𝓣_b(h)` and `sec16Shape w w' γ = Λ_b(h)` for the secant
  `h = (b' - b)/γ` (`fastSecant`);
* `sec16LifespanDiff w w' = T' - T`, `sec16Q w w' = ‖g' - g‖_{C⁰}`,
  `sec16ArcGap w w' = |y' - y|` from the marked arc positions;
* `sec16CubicCoeff Q`, the cubic coefficient of the scalar curvature profile in the axial
  direction at the central section (the coefficient of `prop:quotient-scalar-rate`).

## Sources
* Manuscript (`paper/generic-type-i.tex`), Sections 14--16.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open scoped BigOperators ENNReal Topology Manifold ContDiff

namespace GenericTypeI

section Sec16

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [MeasurableSpace M] [BorelSpace M]

/-- The scale `d(s) = γ e^{λs}`. -/
def sec16ScaleFun (gam lam s : ℝ) : ℝ := gam * Real.exp (lam * s)

/-- The supremum of a real function over the closed interval `[S,H]`. -/
def sec16IntervalSup (f : ℝ → ℝ) (S H : ℝ) : ℝ := sSup (f '' Set.Icc S H)

/-- The chart metric `Q_s = e^s F_s^* g(t_s)` of a marked witness. -/
noncomputable def sec16Chart {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (s : ℝ) : SmoothRiemannianMetric CylinderModel Cylinder :=
  chartPullback (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    (fun t => w.flow.base.metric t) (w.chart s) (w.chart_smooth s) (w.chart_immersion s) s

/-- The normalized secant `h = (b' - b)/γ` of a marked pair. -/
noncomputable def sec16Secant {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) (γ : ℝ) :
    SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
  fastSecant (normalizedInitial w) (normalizedInitial w') γ

/-- `𝓣_b(h)`, the time-translation functional of the reference chart applied to the secant. -/
noncomputable def sec16Time {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) (γ : ℝ) : ℝ :=
  w.functionals.time (sec16Secant w w' γ)

/-- `Λ_b(h)`, the axial-shape functional of the reference chart applied to the secant. -/
noncomputable def sec16Shape {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) (γ : ℝ) : ℝ :=
  w.functionals.shape (sec16Secant w w' γ)

/-- The difference of the original singular times, `ΔT = T' - T`. -/
def sec16LifespanDiff {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) : ℝ :=
  w'.T - w.T

/-- `q = ‖g' - g‖_{C⁰}` in the fixed background metric of the marking. -/
noncomputable def sec16Q {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) : ℝ :=
  tensorCNormSup L.background 0
    (w'.metric.toMetric.toSymmTensor02Field - w.metric.toMetric.toSymmTensor02Field)

/-- The marked-arc distance `d_y = |y' - y|` for two explicitly recorded arc positions. -/
def sec16ArcGapAt (y y' : ℝ) : ℝ := |y' - y|

/-- A marked witness records an arc position. -/
def HasMark {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) : Prop := ∃ y : ℝ, w.mark_arc = some y

/-- The marked-arc distance `d_y = |y' - y|` of two witnesses (zero if either arc position is
not recorded). -/
def sec16ArcGap {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) : ℝ :=
  match w.mark_arc, w'.mark_arc with
  | some y, some y' => |y' - y|
  | _, _ => 0

omit [MeasurableSpace M] [BorelSpace M] in
/-- When both arc positions are recorded, `sec16ArcGap` is the distance of the two positions
(so the fallback value is never used under `HasMark`). -/
theorem sec16ArcGap_eq {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} {y y' : ℝ}
    (hy : w.mark_arc = some y) (hy' : w'.mark_arc = some y') :
    sec16ArcGap w w' = |y' - y| := by
  unfold sec16ArcGap
  rw [hy, hy']

/-- The function `ψ_p(d) = d/(log(e/d))^p` of `prop:secants-polynomial-charts`
(lines 24384--24390), including the value `ψ_p(0) = 0`. -/
def sec16Psi (p d : ℝ) : ℝ :=
  if 0 < d ∧ d < 1 then d / (Real.log (Real.exp 1 / d)) ^ p else 0

/-- A base point of the central sphere, used to evaluate the axial scalar profile. -/
noncomputable def baseSphere : CylinderSphere :=
  Classical.choice (inferInstance : Nonempty CylinderSphere)

/-- The cubic coefficient of the scalar curvature profile in the axial direction at the base
point of the central section: the coefficient of `x³` in the expansion of
`x ↦ R(Q)(base, x)` at `x = 0`.  This is the coefficient of `prop:quotient-scalar-rate`
(lines 21400--21410 and 25200--25205). -/
noncomputable def sec16CubicCoeff (Q : SmoothRiemannianMetric CylinderModel Cylinder) : ℝ :=
  iteratedDeriv 3 (fun x : ℝ =>
    metricScalarAt (I := CylinderModel) (M := Cylinder) Q (baseSphere, x)) 0 / 6

/-- The chart of a marked witness is reflected (the marking's cylinder type is reflected). -/
def sec16Reflected {X : CylinderExponents}
    {L : Marking X (M := M)} : Prop :=
  L.kind.isReflected

/-- The normalized difference `‖b' - b‖_{C⁰}` of two marked witnesses, used by the rows
that quote `‖b'-b‖` or `d∞(b,b')`. -/
noncomputable def sec16NormalizedQ {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) : ℝ :=
  tensorCNormSup L.background 0 (normalizedInitial w - normalizedInitial w')

/-- `𝓣_b(Δg)` for the raw initial difference `Δg = g' - g` of two marked witnesses. -/
noncomputable def sec16TimeDiff {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) : ℝ :=
  w.functionals.time
    (w'.metric.toMetric.toSymmTensor02Field - w.metric.toMetric.toSymmTensor02Field)

/-- `Λ_b(Δg)` for the raw initial difference `Δg = g' - g`. -/
noncomputable def sec16ShapeDiff {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L) : ℝ :=
  w.functionals.shape
    (w'.metric.toMetric.toSymmTensor02Field - w.metric.toMetric.toSymmTensor02Field)

/-- The normalization `Γ = L + |ΔT|` of rows 13 and 15. -/
def sec16Gamma (L ΔT : ℝ) : ℝ := L + |ΔT|

/-- The cubic coefficient of the chart metric at a prescribed time. -/
noncomputable def sec16CubicCoeffAt {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (s : ℝ) : ℝ :=
  sec16CubicCoeff (sec16Chart w s)

/-- The Hölder closeness of the pulled-back target metric to the reference metric, in a
frame `e_i` of the model cylinder: the `α`-Hölder seminorm of every component of
`u^*Q_1 - Q_0` is at most `ε`.  Together with `mapCloseness k` this is the `C^{k,α}`
bound of the comparison. -/
noncomputable def sec16HolderClose (α : ℝ)
    (Q0 Q1 : SmoothRiemannianMetric CylinderModel Cylinder)
    (u : Cylinder → Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p) (ε : ℝ) : Prop :=
  ∀ i j : Fin 3,
    holderSeminorm α (fun p : Cylinder =>
      Q1.inner (u p)
          (mfderiv (I := CylinderModel) (I' := CylinderModel) u p (frame p i))
          (mfderiv (I := CylinderModel) (I' := CylinderModel) u p (frame p j))
        - Q0.inner p (frame p i) (frame p j)) ≤ ε

/-- The data of the stopped comparison of `lem:critical-overlap`, with the endpoint
coefficient `a` as a **function of the endpoint** `F` (the manuscript's `a(F)`), together
with the reference and target metrics, the stopping time and the cutoff width. -/
structure Sec16StoppedData (X : CylinderExponents) where
  gamma : ℝ
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1
  S : ℝ
  F : ℝ
  H : ℝ
  S_stop : ℝ
  Q : ℝ → SmoothRiemannianMetric CylinderModel Cylinder
  G : ℝ → SmoothRiemannianMetric CylinderModel Cylinder
  xi : ℝ → ℝ
  aF : ℝ → ℝ
  /-- `a(F)` is the normalized axial component of `G_F - Q_F`, the time-translation
  coefficient of the stopped comparison. -/
  aF_eq : ∀ F : ℝ, aF F = Real.exp (-F) *
    (∫ p : Cylinder, axialMetricComponent (Q F) (G F) p ∂cylinderGaussianMeasure)
  ctrim : ℝ
  ctrim_pos : 0 < ctrim
  S_eq : S = X.a0 * Real.log (1 / gamma)
  stop_eq : S_stop = firstExit S H (S ^ X.ell) xi
  F_lower : S + 4 ≤ F
  F_mem : F ≤ H
  xi_le : ∀ s ∈ Set.Icc S F, |xi s| ≤ S ^ X.ell

/-- Hypothesis `(H_F)` for the projection estimate, on two marked witnesses: the chart
metrics are close on the tube, the velocity errors are small, and the forcing of the
linearized system is bounded.  This records the metric, velocity and forcing components of
lines 16283--16310. -/
structure Sec16HFHypothesis (X : CylinderExponents)
    (L : Marking X (M := M))
    (w w' : MarkedWitness X L) where
  gamma : ℝ
  S : ℝ
  F : ℝ
  δ : ℝ
  gamma_pos : 0 < gamma
  S_pos : 0 < S
  S_le_F : S ≤ F
  delta_nonneg : 0 ≤ δ
  /-- Metric closeness of the reference chart. -/
  metric_close : ∀ s ∈ Set.Icc S F,
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube 1 1 S) 2 (sec16Chart w s) cylinderMetric cylinderMetric ≤ δ
  /-- Metric closeness of the target chart. -/
  metric_close_target : ∀ s ∈ Set.Icc S F,
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube 1 1 S) 2 (sec16Chart w' s) cylinderMetric cylinderMetric ≤ δ
  /-- The velocity error of the reference chart is small. -/
  velocity_close : ∀ s ∈ Set.Icc S F,
    oneFormCNormSupOn (axialTube 1 1 S) 0 (w.velocityForm s) ≤ δ
  /-- The velocity error of the target chart is small. -/
  velocity_close_target : ∀ s ∈ Set.Icc S F,
    oneFormCNormSupOn (axialTube 1 1 S) 0 (w'.velocityForm s) ≤ δ
  /-- The reference chart image of the half-tube lies in the target chart image of the
  tube (the domain inclusion of `(H_F)`). -/
  tube_contains : ∀ s ∈ Set.Icc S F, ∀ z : Cylinder, |axial z| ≤ S / 2 →
    ∃ z' : Cylinder, |axial z'| ≤ S ∧ w.chart s z = w'.chart s z'
  /-- The inverse image inclusion of `(H_F)`. -/
  inverse_tube_contains : ∀ s ∈ Set.Icc S F, ∀ z' : Cylinder, |axial z'| ≤ S / 2 →
    ∃ z : Cylinder, |axial z| ≤ S ∧ w'.chart s z' = w.chart s z
  /-- The normalized Ricci--DeTurck perturbation is bounded by `C S δ`. -/
  K_bound : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Icc S F,
    tensorCNormSup cylinderMetric 0
      ((sec16Chart w s).toSymmTensor02Field -
        (sec16Chart w' s).toSymmTensor02Field) ≤ C * S * δ
  /-- The forcing of the linearized system. -/
  forcing : ℝ → Cylinder → ℝ
  /-- The forcing bound with constants tied to `S` and the marking exponent `P`. -/
  forcing_bound : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Icc S F, ∀ p : Cylinder,
    |axial p| ≤ S → |forcing s p| ≤ C * S ^ (-X.P)

/-- `g(0)`-divergence-free symmetric two-tensors, in a frame `e_i`: the contraction
`∑_i ∇_{e_i} A(e_i, ·)` vanishes. -/
noncomputable def sec16DivFree {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (frame : (x : N) → Fin (Module.finrank ℝ E) → TangentSpace I x)
    (A : SymmTensor02Field I N) : Prop :=
  ∀ (x : N) (v : TangentSpace I x),
    ∑ i : Fin (Module.finrank ℝ E),
      (CheegerGromovCompactness.iterCov (I := I) g 2 A.toTensor0SField 1 x)
        (fun k => if k = 0 then frame x i else if k = 1 then frame x i else v) = 0

end Sec16

/-! ## Material arcs on a marked witness -/

section Material

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [MeasurableSpace M] [BorelSpace M]

/-- The physical length of a curve, as the supremum of inscribed polygon lengths. -/
noncomputable def sec16PathLength (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (γ : ℝ → M) (a b : ℝ) : ℝ :=
  sSup {L : ℝ | ∃ (n : ℕ) (t : Fin (n + 1) → ℝ),
    Monotone t ∧ t 0 = a ∧ t ⟨n, Nat.lt_succ_self n⟩ = b ∧
      L = ∑ i : Fin n, (letI : MetricSpace M := inducedMetricSpace g;
        dist (γ (t i.castSucc)) (γ (t i.succ)))}

/-- The data of the material-arc theorem on a marked witness: the tube radius `C₀`, chart
constants `C`, `P`, times `J ≤ H`, the prescribed material point `p'`, the moving endpoint `p`,
and a fixed material arc `α` in chart coordinates. -/
structure MaterialArcData (X : CylinderExponents)
    (L : Marking X (M := M))
    (w : MarkedWitness X L) where
  /-- The tube radius `C₀`. -/
  C0 : ℝ
  /-- The chart constant `C`. -/
  C : ℝ
  /-- The exponent `P > 1`. -/
  P : ℝ
  /-- The initial time `J`. -/
  J : ℝ
  /-- The horizon `H`. -/
  H : ℝ
  /-- The prescribed material point. -/
  p' : M
  /-- The moving material endpoint. -/
  p : ℝ → M
  /-- The fixed material arc in chart coordinates. -/
  alpha : ℝ → ℝ → Cylinder
  /-- The arc is continuous at every time. -/
  alpha_continuous : ∀ s, Continuous (alpha s)

namespace MaterialArcData

variable {X : CylinderExponents}
  {L : Marking X (M := M)}
  {w : MarkedWitness X L}

/-- The initial length `d = length_{g_J}(α)` of the material arc for the physical metric. -/
noncomputable def initialLength (D : MaterialArcData X L w) : ℝ :=
  sec16PathLength (w.flow.base.metric D.J)
    (fun u => w.chart D.J (D.alpha D.J u)) 0 1

/-- `p'` lies in `F_s({|x| ≤ C₀})` throughout `J ≤ s ≤ H`. -/
def IsNearCentralSurface (D : MaterialArcData X L w) : Prop :=
  ∀ s ∈ Set.Icc D.J D.H, ∃ z : Cylinder, |axial z| ≤ D.C0 ∧ w.chart s z = D.p'

/-- `α` is a fixed material arc from `p'` to `p`: its **image in the manifold** is
time-independent, `w.chart s (α_s u) = w.chart J (α_J u)`, while its chart coordinates move
with the chart; its physical endpoints are `p'` and `p(s)`. -/
def IsMaterialArc (D : MaterialArcData X L w) : Prop :=
  (∀ s ∈ Set.Icc D.J D.H, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    w.chart s (D.alpha s u) = w.chart D.J (D.alpha D.J u)) ∧
    (∀ s ∈ Set.Icc D.J D.H, w.chart s (D.alpha s 0) = D.p' ∧
      w.chart s (D.alpha s 1) = D.p s)

/-- The chart hypothesis `‖Q_s - ḡ‖_{C²} ≤ C s^{-P}` on `|x| < C₀ + 3`. -/
noncomputable def ChartBound (D : MaterialArcData X L w) : Prop :=
  ∀ s ∈ Set.Icc D.J D.H,
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube 1 1 (D.C0 + 3)) 2 (sec16Chart w s) cylinderMetric cylinderMetric
      ≤ D.C * s ^ (-D.P)

/-- The arc remains in `F_s({|x| < C₀ + 2})`. -/
def RemainsInTube (D : MaterialArcData X L w) : Prop :=
  ∀ s ∈ Set.Icc D.J D.H, ∀ u ∈ Set.Icc (0 : ℝ) 1, |axial (D.alpha s u)| < D.C0 + 2

/-- The physical length bound `length_{g_s}(α) ≤ C' d`. -/
noncomputable def LengthBound (D : MaterialArcData X L w) (C' : ℝ) : Prop :=
  ∀ s ∈ Set.Icc D.J D.H,
    sec16PathLength (w.flow.base.metric s)
      (fun u => w.chart s (D.alpha s u)) 0 1 ≤ C' * D.initialLength

/-- The distance bound `d_{e^s g_s}(p,p') ≤ C' e^{s/2} d`. -/
noncomputable def DistanceBound (D : MaterialArcData X L w) (C' : ℝ) : Prop :=
  ∀ s ∈ Set.Icc D.J D.H,
    (letI : MetricSpace M := inducedMetricSpace
      (scaleMetric (Real.exp s) (Real.exp_pos s) (w.flow.base.metric s));
      dist D.p' (D.p s)) ≤ C' * Real.exp (s / 2) * D.initialLength

end MaterialArcData

end Material

/-! ## Graph covers for the genericity corollaries -/

/-- `IsLipschitzWith K f`: `f` is Lipschitz with the real constant `K`. -/
def sec16LipschitzWith {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (K : ℝ) (f : α → β) : Prop :=
  ∀ x y, dist (f x) (f y) ≤ K * dist x y

/-- A set of parameters `S ⊆ ℝ^k` is contained in countably many Lipschitz graphs over
`(k-1)`-dimensional parameter planes. -/
def sec16LipschitzGraphCover (k : ℕ) (S : Set (Fin k → ℝ)) : Prop :=
  ∃ (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (n : ℕ → Fin k → ℝ)
      (φ : ℕ → (Fin k → ℝ) → ℝ) (K : ℝ),
    (∀ j, P j ≠ 0) ∧ (∀ j, n j ∉ LinearMap.ker (P j)) ∧
      (∀ j, sec16LipschitzWith K (φ j)) ∧
      S ⊆ ⋃ j, {x : Fin k → ℝ | ∃ z : LinearMap.ker (P j),
        x = (z : Fin k → ℝ) + φ j (z : Fin k → ℝ) • n j}

/-- A set is contained in countably many compact sets of `d`-dimensional Hausdorff measure
zero. -/
def sec16HausdorffNullCover {Y : Type} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (d : ℝ) (S : Set Y) : Prop :=
  ∃ K : ℕ → Set Y, (∀ j, IsCompact (K j)) ∧ S ⊆ ⋃ j, K j ∧
    ∀ j, MeasureTheory.Measure.hausdorffMeasure d (K j) = 0

/-- `AffineLineNull K e`: every affine line parallel to the nonzero direction `e` meets `K`
in a set of one-dimensional Lebesgue measure zero. -/
def sec16AffineLineNull {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (K : Set Y) (e : Y) : Prop :=
  ∀ a : Y, (volume : Measure ℝ) {t : ℝ | a + t • e ∈ K} = 0

/-- A set is contained in countably many closed sets, each null on every affine line in a
nonzero direction. -/
def sec16UniformClosedCover {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∃ (K : ℕ → Set Y) (e : ℕ → Y),
    (∀ j, IsClosed (K j)) ∧ S ⊆ ⋃ j, K j ∧
      ∀ j, e j ≠ 0 ∧ sec16AffineLineNull (K j) (e j)

end GenericTypeI
