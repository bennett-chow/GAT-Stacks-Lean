/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJointChart
import OriginalDiscRicciDensitySources

/-! # Three moving rates for the original Kähler solution -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- One twisted chart across all regular times. Its entries
are the physical pullback on the target. Both affine cancellations
and the trace rate use those same entries. -/
def nativeDiscPhysicalRatesContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → (∀ t ∈ D.regular, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
  ∀ x : M,
    let c := chartAt E x
    let α := fun r =>
      DifferentialForm.chartPullback c (canonicalFundamentalForm (S.family.metric r))
    let b := Tensor.Coordinates.chartModelBasis E
    ∃ G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ,
      (∀ r p a d, G r p a d = α r p ![a, Complex.I • d]) ∧
      (∀ r ∈ D.regular, ∀ z ∈ c.target,
        G r z = pullbackMetricCoefficients (S.family.metric r) c.symm z) ∧
      (∀ u w, ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.1 p.2 u w) (D.regular ×ˢ c.target)) ∧
      ∀ t ∈ D.regular, nativePositiveChart c.target (G t) ∧
      ∀ z ∈ c.target, ∀ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        Matrix.of (fun i j => G t z (e i) (e j)) = 1 →
        let L := fun p => Real.log (Real.sqrt (Matrix.of (fun i j => G t p (b i) (b j))).det)
        let T := fun r p => ∑ i, G r p (b i) (b i)
        let P := nativeParallelField (G t) z
        let N := fun (r : ℝ) (a p : E) => G r p (P a p) (P a p)
        HasDerivAt (fun r => T r z) (-(∑ i, nativeKahlerForcing L (b i) (b i) z)) t ∧
        ∀ a d v : E, G t z a a = 1 → G t z d d = 1 → G t z v v = 1 →
          let Q := fun r => N r a * N r d * N r v
          let B := fun r => nativeConnectionComponent (G r) (P a) (P d) (P v)
          Q t z = 1 ∧ fderiv ℝ (Q t) z = 0 ∧
          HasDerivAt (fun r => Q r z) (-(nativeMetricTrace e z (Q t))) t ∧
          HasDerivAt (fun r => B r z) (-(nativeMetricTrace e z (B t))) t

open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private clock_metric_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution
open private chart_twist from OriginalKahlerConnectionSources

omit [T2Space M] [SigmaCompactSpace M] in
private lemma rates_twist (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (x : M) :
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c (canonicalFundamentalForm g)
    let G := fun z => chart_twist (α z)
    nativePositiveChart c.target G ∧
      ∀ z ∈ c.target, G z = pullbackMetricCoefficients g c.symm z := by
  intro c α G
  have hm := clock_metric_pair g hg
  have hp : ∀ y, PosAt (canonicalFundamentalForm g) y := by
    intro y v hv
    rw [← hm]
    exact g.pos y v hv
  obtain ⟨H, hH, hpos, _⟩ := native_chart_connection _ (hermitian_reference g hg.1).1 hp hg.2 x
  have h : H = G := by
    funext p
    ext a d
    exact hH p a d
  refine ⟨h ▸ hpos, ?_⟩
  intro z hz
  ext u w
  let m := mfderiv II II c.symm z
  have hi := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hj : J (c.symm z) (m w) = m (Complex.I • w) := canonicalJ_mfderiv_symm hi hz w
  change canonicalFundamentalForm g (c.symm z) (fun i => m (![u, Complex.I • w] i)) =
    g.inner (c.symm z) (m u) (m w)
  rw [hm, hj]
  apply congrArg (canonicalFundamentalForm g (c.symm z))
  funext i
  fin_cases i <;> rfl

omit [SigmaCompactSpace M] in
/-- Transfer the physical equation as a germ in both variables,
then freeze only the three affine fields at the contact clock. -/
theorem native_disc_physical_rates {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscPhysicalRatesContract S := by
  intro hS hg x c α b
  let G := fun r p => chart_twist (α r p)
  let H := fun r => pullbackMetricCoefficients (S.family.metric r) c.symm
  have hpos (r) (hr : r ∈ D.regular) : nativePositiveChart c.target (G r) :=
    (rates_twist _ (hg r hr) x).1
  have he (r) (hr : r ∈ D.regular) (p) (hp : p ∈ c.target) : G r p = H r p :=
    (rates_twist _ (hg r hr) x).2 p hp
  have hs (u w) : ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.1 p.2 u w) (D.regular ×ˢ c.target) := by
    apply (native_disc_joint_chart S hS x u w).congr
    intro p hp
    rw [he _ hp.1 _ hp.2]
  refine ⟨G, fun _ _ _ _ => rfl, he, hs, ?_⟩
  intro t ht
  refine ⟨hpos t ht, ?_⟩
  intro z hz e ho L T P N
  let l := fun p => Real.log (Real.sqrt (Matrix.of (fun i j => H t p (b i) (b j))).det)
  have htime (u w p : E) (hp : p ∈ c.target) :
      HasDerivAt (fun r => G r p u w) (-(nativeKahlerForcing L u w p)) t := by
    have hl : L =ᶠ[𝓝 p] l := by
      filter_upwards [c.open_target.mem_nhds hp] with q hq
      unfold L l
      rw [he _ ht q hq]
    have hF : nativeKahlerForcing L u w p = nativeKahlerForcing l u w p := by
      unfold nativeKahlerForcing
      rw [(hl.fderiv (𝕜 := ℝ)).fderiv_eq]
    rw [hF]
    apply ((native_disc_chart_law S hS t ht (hg t ht) x).2 p hp u w).congr_of_eventuallyEq
    filter_upwards [D.regular_isOpen.mem_nhds ht] with r hr
    rw [he _ hr p hp]
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun i _ => htime (b i) (b i) z hz
  have hm := clock_metric_pair _ (hg t ht)
  have hp : ∀ y, PosAt (canonicalFundamentalForm (S.family.metric t)) y := by
    intro y v hv
    rw [← hm]
    exact (S.family.metric t).pos y v hv
  refine native_disc_contact_rate _ (hermitian_reference _ (hg t ht).1).1 hp (hg t ht).2
    x G t z hz (fun _ _ _ => rfl) ?_ ?_ b e ho ?_
  · filter_upwards [D.regular_isOpen.mem_nhds ht] with r hr using hpos r hr
  · exact fun u w => (hs u w).contDiffAt
      (prod_mem_nhds (D.regular_isOpen.mem_nhds ht) (c.open_target.mem_nhds hz))
  intro u w
  filter_upwards [c.open_target.mem_nhds hz] with p h using htime u w p h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_physical_rates))

end DifferentialGeometry.PDE.RicciFlow
end
