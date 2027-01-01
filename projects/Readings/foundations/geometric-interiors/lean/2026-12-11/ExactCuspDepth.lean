import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceDist_S26
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceWindow_S26
import DifferentialGeometry.Geometry.Metric.Distance.Basic

/-! # Distance from a point of a hyperbolic cusp to the whole embedded core -/

noncomputable section
open Set Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.Manifold GC.Endpoint GC.LongTime.Ch12
open scoped Manifold ContDiff ENNReal

namespace RicciFlowStacksProject.CuspDepth

universe u
variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)
  (i : Fin T.count)

/-- Normal height in the cusp, represented as an actual point in H. -/
def point (θ : Torus) (s : ℝ) : H.Carrier := T.cuspMap i (θ, halfSpaceOneLift s)

private theorem lift_height {s : ℝ} (hs : 0 ≤ s) : (halfSpaceOneLift s).val 0 = s := by
  change max s 0 = s
  exact max_eq_left hs

private theorem lift_zero : halfSpaceOneLift 0 = halfZero := by
  apply Subtype.ext
  ext j
  obtain rfl := Subsingleton.elim j 0
  exact lift_height (by norm_num)

private theorem core_outside_open_cusp (x : T.core.Carrier) :
    T.inclusion x ∉ T.cuspMap i '' {q : CuspHalfSpace | 0 < q.2.val 0} := by
  rintro ⟨q, hq, heq⟩
  have hx : T.inclusion x ∈ range T.inclusion ∩ range (T.cuspMap i) :=
    ⟨⟨x,rfl⟩, ⟨q,heq⟩⟩
  rw [T.intersection] at hx
  obtain ⟨θ,hθ⟩ := hx
  have he := (T.cuspEmbedding i).isEmbedding.injective (heq.trans hθ.symm)
  have hz := congrArg (fun z : CuspHalfSpace => z.2.val 0) he
  change q.2.val 0 = 0 at hz
  exact hq.ne' hz

/-- Every point of the compact core is at least the outward height away.
This lower bound uses ambient distance and allows paths leaving the cusp. -/
theorem height_le_distance_to_core (θ : Torus) {s : ℝ} (hs : 0 ≤ s) (x : T.core.Carrier) :
    ENNReal.ofReal s ≤ riemannianEDistOf H.metric (point T i θ s) (T.inclusion x) := by
  rcases hs.eq_or_lt with rfl | hspos
  · simp
  have hz := lift_height hspos.le
  have hlow := ofReal_height_sub_le_edist_S26 T i (θ, halfSpaceOneLift s) le_rfl
    (show 0 < (halfSpaceOneLift s).val 0 by rwa [hz]) (core_outside_open_cusp T i x)
  simpa [point, hz] using hlow

/-- The infimum over the core is attained at the foot on its boundary torus. -/
theorem exact_distance_to_core (θ : Torus) {s : ℝ} (hs : 0 ≤ s) :
    riemannianEDistOf H.metric (point T i θ s) (T.inclusion (T.boundary.torusMap i θ)) =
      ENNReal.ofReal s ∧
    (⨅ x : T.core.Carrier, riemannianEDistOf H.metric (point T i θ s) (T.inclusion x)) =
      ENNReal.ofReal s := by
  have huw := edist_cusp_ray_le_S26 T i θ hs
  rw [lift_zero, T.cusp_zero, DifferentialGeometry.riemannianEDistOf_comm] at huw
  have he := le_antisymm huw (height_le_distance_to_core T i θ hs _)
  refine ⟨he, le_antisymm ?_ (le_iInf (height_le_distance_to_core T i θ hs))⟩
  exact (iInf_le _ (T.boundary.torusMap i θ)).trans he.le

/-- The horizontal speed in the ambient metric at height s is exp(-s/2)
times the speed on the starting flat torus. -/
theorem horizontal_speed (θ : Torus) {s : ℝ} (hs : 0 ≤ s) (v : TangentSpace torusModel θ) :
    let q : CuspHalfSpace := (θ, halfSpaceOneLift s)
    let V : TangentSpace halfCollarModel q := (v, 0)
    let W := mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) q V
    Real.sqrt (H.metric.inner (T.cuspMap i q) W W) =
      Real.exp (-s/2) * Real.sqrt ((T.cusp i).torusMetric.inner θ v v) := by
  let q : CuspHalfSpace := (θ, halfSpaceOneLift s)
  let V : TangentSpace halfCollarModel q := (v, 0)
  change Real.sqrt (H.metric.inner (T.cuspMap i q) _ _) = _
  calc
    _ = Real.sqrt ((T.cusp i).metric.inner q V V) := congrArg Real.sqrt (T.cuspIsometry i q V V)
    _ = Real.sqrt (Real.exp (-s) * (T.cusp i).torusMetric.inner θ v v) := by
      apply congrArg Real.sqrt
      have he := (T.cusp i).metric_formula q V V
      change _ = (0:ℝ) * 0 + Real.exp (-(halfSpaceOneLift s).val 0) * _ at he
      simpa only [zero_mul, zero_add, lift_height hs] using he
    _ = _ := by rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]


/-- Geometric length of a smooth parametrized curve on the unit interval. -/
def lengthOnUnitInterval {E A X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace A] {I : ModelWithCorners ℝ E A}
    [TopologicalSpace X] [ChartedSpace A X] [IsManifold I ∞ X] (g : SmoothRiemannianMetric I X) (γ : ℝ → X) : ℝ :=
  ∫ t in (0:ℝ)..1, Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) I γ t 1)
    (mfderiv 𝓘(ℝ,ℝ) I γ t 1))

/-- The entire parametrized curve in the embedded cusp has the scaled length.
A closed curve on the original torus gives its parallel closed curve at height s. -/
theorem parallel_curve_length (θ : ℝ → Torus) (hθ : ContMDiff 𝓘(ℝ,ℝ) torusModel ∞ θ)
    {s : ℝ} (hs : 0 ≤ s) :
    lengthOnUnitInterval (I := 𝓡 3) H.metric (fun t => point T i (θ t) s) =
      Real.exp (-s/2) * lengthOnUnitInterval (I := torusModel) (T.cusp i).torusMetric θ := by
  let lift : ℝ → CuspHalfSpace := fun t => (θ t, halfSpaceOneLift s)
  have hl : ContMDiff 𝓘(ℝ,ℝ) halfCollarModel ∞ lift := hθ.prodMk contMDiff_const
  have hd (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) halfCollarModel lift t 1 =
      (mfderiv 𝓘(ℝ,ℝ) torusModel θ t 1, (0 : EuclideanSpace ℝ (Fin 1))) := by
    have he := mfderiv_prodMk (hθ.mdifferentiableAt (by simp))
      (mdifferentiableAt_const (I := 𝓘(ℝ,ℝ)) (I' := 𝓡∂ 1) (x := t) (c := halfSpaceOneLift s))
    rw [mfderiv_const] at he
    exact congrArg (fun L => L (1:ℝ)) he
  unfold lengthOnUnitInterval
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hcomp := mfderiv_comp_apply t
    ((T.cuspEmbedding i).contMDiff.mdifferentiableAt (by simp) (x := lift t))
    (hl.mdifferentiableAt (by simp)) (1 : ℝ)
  change mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (fun t => point T i (θ t) s) t 1 = _ at hcomp
  have hvel := hcomp.trans (congrArg (mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (lift t)) (hd t))
  exact (congrArg (fun w : TangentSpace (𝓡 3) (point T i (θ t) s) =>
    Real.sqrt (H.metric.inner (point T i (θ t) s) w w)) hvel).trans (horizontal_speed T i (θ t) hs _)

/-- After n equally long steps, the distance to the core is 2n log 2 and every
parallel curve has exactly 2⁻ⁿ times its original length. -/
theorem successive_halvings (θ : ℝ → Torus) (hθ : ContMDiff 𝓘(ℝ,ℝ) torusModel ∞ θ) (n : ℕ) :
    let s := 2 * (n : ℝ) * Real.log 2
    (⨅ x : T.core.Carrier, riemannianEDistOf H.metric (point T i (θ 0) s) (T.inclusion x)) =
      ENNReal.ofReal s ∧
    lengthOnUnitInterval (I := 𝓡 3) H.metric (fun t => point T i (θ t) s) =
      (1/2:ℝ)^n * lengthOnUnitInterval (I := torusModel) (T.cusp i).torusMetric θ := by
  dsimp only
  have hs : 0 ≤ 2 * (n:ℝ) * Real.log 2 := by positivity
  refine ⟨(exact_distance_to_core T i (θ 0) hs).2, ?_⟩
  rw [parallel_curve_length T i θ hθ hs]
  congr 1
  rw [show -(2*(n:ℝ)*Real.log 2)/2 = (n:ℝ)*(-(Real.log 2)) by ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]

end RicciFlowStacksProject.CuspDepth
