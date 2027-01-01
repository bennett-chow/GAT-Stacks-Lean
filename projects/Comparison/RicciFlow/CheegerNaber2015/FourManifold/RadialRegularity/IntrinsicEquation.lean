import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.IntrinsicTrace
import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.IntrinsicVolume

/-! The original marked radial identity tested on the actual smooth coefficient manifold. -/
noncomputable section
open Manifold Metric Set MeasureTheory Function Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Integral.Measure DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
variable {n : ℕ} {s r : ℝ}
local notation "E" => Coordinates n

/-- The zero extension of a compactly supported smooth scalar on the open parameter manifold
is globally Euclidean smooth and has support in its chart. -/
theorem parameterScalar_contDiff_of_compact {f : coordinateBall n s → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (parameterScalar f) ∧ tsupport (parameterScalar f) ⊆ ball 0 s := by
  let K := (Subtype.val : coordinateBall n s → E) '' tsupport f
  have hK : IsCompact K := hc.image continuous_subtype_val
  have hs : support (parameterScalar f) ⊆ K := by
    intro x hx
    by_cases hy : x ∈ ball 0 s
    · let z : coordinateBall n s := ⟨x,hy⟩
      exact ⟨z,subset_tsupport f (fun hz => hx ((parameterScalar_apply f z).trans hz)),rfl⟩
    · exact (hx (by simp only [parameterScalar,dite_eq_right hy])).elim
  have hU : tsupport (parameterScalar f) ⊆ ball 0 s :=
    (closure_minimal hs hK.isClosed).trans (fun _ ⟨z,_,hx⟩ => hx ▸ z.property)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,hU⟩
  by_cases hx : x ∈ ball 0 s
  · exact (contDiffOn_parameterScalar hf).contDiffAt (isOpen_ball.mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hU ht)))

variable {G : C(coordinateBall n r, MetricCoefficients n)} {hsr : s ≤ r}
    {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}
private local instance : MeasurableSpace (coordinateBall n s) := borel _
private local instance : BorelSpace (coordinateBall n s) := ⟨rfl⟩

/-- The coordinate identity for distance squared is exactly the native distributional
Laplace–Beltrami identity on the smooth open parameter manifold. -/
theorem IsCoefficientMetric.intrinsic_radial_equation [Nontrivial E]
    (hg : IsCoefficientMetric G hsr g) (p : coordinateBall n s)
    (hΓ : ∀ x ∈ ball 0 s, ∀ k : ModelIndex n,
      ∑ i, ∑ j, limitInverseEntry G i j x * limitConnection G i j k x = 0)
    {d : E → ℝ} (hd : ContinuousOn d (closedBall 0 s)) {c : ℝ}
    (hP : ∀ (u : E → ℝ), ContDiff ℝ ∞ u → support u ⊆ closedBall 0 s →
      (∫ z in closedBall 0 s, limitVolumeDensity G z * (d z ^ 2 * limitTestLaplacian G u z)) =
        c * (∫ z in closedBall 0 s, limitVolumeDensity G z * u z))
    {f : coordinateBall n s → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    (∫ z, d z ^ 2 * laplacian (LeviCivita g) g f z ∂riemannianVolumeMeasure (𝓡 n) _ g) =
      c * ∫ z, f z ∂riemannianVolumeMeasure (𝓡 n) _ g := by
  have hCD := parameterScalar_contDiff_of_compact hf hfc
  let L := laplacian (LeviCivita g) g f
  have hLc := (contMDiff_laplacian_leviCivita g hf).continuous
  have hL0 {x} (hx : x ∉ tsupport f) : L x = 0 := by
    have he := laplacian_congr_of_eventuallyEq (LeviCivita g) g (hf x) contMDiffAt_const
      (notMem_tsupport_iff_eventuallyEq.mp hx)
    exact he.trans (laplacian_const ..)
  have hD : Continuous (fun z : coordinateBall n s => d z) :=
    (continuousOn_iff_continuous_domRestrict.mp (hd.mono ball_subset_closedBall))
  have hLcpt : HasCompactSupport (fun z : coordinateBall n s => d z ^ 2 * L z) :=
    HasCompactSupport.of_support_subset_isCompact hfc fun x hx => by
      by_contra hn
      exact hx (show d x ^ 2 * L x = 0 by rw [hL0 hn,mul_zero])
  have hmeasure : ball (0 : E) s =ᵐ[volume] closedBall 0 s :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 s).le
      isOpen_ball.measurableSet.nullMeasurableSet (measure_closedBall_lt_top.ne)
  have hEq := hP (parameterScalar f) hCD.1
    (((subset_tsupport _).trans hCD.2).trans ball_subset_closedBall)
  rw [← Measure.restrict_congr_set hmeasure] at hEq
  rw [hg.integral_volume_eq p (F := fun z => d z ^ 2 * L z) ((hD.pow 2).mul hLc) hLcpt,
    hg.integral_volume_eq p hf.continuous hfc]
  apply Eq.trans _ hEq
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro x hx
  let z : coordinateBall n s := ⟨x,hx⟩
  change limitVolumeDensity G x * parameterScalar _ (z : E) = _
  rw [parameterScalar_apply, show L z = _ from hg.laplacian_eq_limitTestLaplacian hΓ z hf]

end DifferentialGeometry.HarmonicRadius
