import Continuation.SignatureJacobiEquation.MetricCommutator
import Continuation.DiracNormalDensity.PartialMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface

/-! The original Jacobi equation follows locally from a geodesic variation. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong AlongCurve Geodesic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def curveVelocity (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

def IsJacobiAt [T2Space M] [I.Boundaryless] (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : Prop :=
  covDerivAlong g γ (fun s => covDerivAlong g γ J s) t +
    riemannOp (LeviCivita g) (γ t) (J t) (curveVelocity γ t) (curveVelocity γ t) = 0

def IsJacobiAlong [T2Space M] [I.Boundaryless] (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∀ t : ℝ, IsJacobiAt g γ J t

variable [I.Boundaryless]

omit [I.Boundaryless] in
private theorem metric_surface_symmetry_native
    (g : SmoothRiemannianMetric I M) {f : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 f p) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection I M).alongCurve (fun s => f (s, p.2))
        (fun s => curveVelocity (fun t => f (s, t)) p.2) p.1 =
      (CovariantDerivative.leviCivitaConnection I M).alongCurve (fun t => f (p.1, t))
        (fun t => curveVelocity (fun s => f (s, t)) p.1) p.2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have ht : (CovariantDerivative.leviCivitaConnection I M).IsTorsionFree :=
    (CovariantDerivative.leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)
  let : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  have hs := CovariantDerivative.alongCurve_curveVelocity_comm
    (CovariantDerivative.leviCivitaConnection I M) ht
    (f := fun s t => f (s, t)) (u := p.1) (v := p.2) (by simpa using hf)
  simpa only [TauCeti.Manifold.curveVelocity_apply, curveVelocity] using hs.symm

/-- The two mixed covariant derivatives of a locally C2 surface agree. -/
theorem covDerivAlong_surface_velocity_comm
    (g : SmoothRiemannianMetric I M) {f : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 f p) :
    covDerivAlong g (fun s => f (s, p.2))
        (fun s => curveVelocity (fun t => f (s, t)) p.2) p.1 =
      covDerivAlong g (fun t => f (p.1, t))
        (fun t => curveVelocity (fun s => f (s, t)) p.1) p.2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hx : extChartAt I (f p) (f p) ∈ interior ((extChartAt I (f p)).target : Set E) := by
    rw [(isOpen_extChartAt_target (f p)).interior_eq]
    exact mem_extChartAt_target (f p)
  exact (covDerivAlong_eq_alongCurve g (fun s => f (s, p.2))
    (fun s => curveVelocity (fun t => f (s, t)) p.2) p.1 hx).trans
      ((metric_surface_symmetry_native g hf).trans
        (covDerivAlong_eq_alongCurve g (fun t => f (p.1, t))
          (fun t => curveVelocity (fun s => f (s, t)) p.1) p.2 hx).symm)

omit [I.Boundaryless] in
private theorem covDerivAlong_zero (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ) :
    covDerivAlong g γ (fun _ => 0) t = 0 := by
  unfold covDerivAlong chartCovDerivAlong chartRepAt
  simp only [map_zero]
  change (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t)
    (deriv (fun _ : ℝ => (0 : E)) t +
      chartChristoffelContraction g (γ t) (deriv (chartCurve (γ t) γ) t) 0
        (chartCurve (γ t) γ t)) = 0
  rw [chartChristoffelContraction_symm, chartChristoffelContraction_zero_left,
    deriv_const, zero_add, map_zero]

/-- A locally smooth geodesic variation has a Jacobi variation field. Only a germ
of zero acceleration in the transverse parameter is required. -/
theorem isJacobiAt_variationField_of_eventually_covDerivAlong_velocity_eq_zero [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p)
    (hzero : ∀ᶠ s in 𝓝 p.1,
      covDerivAlong g (fun t => f (s, t)) (curveVelocity (fun t => f (s, t))) p.2 = 0) :
    IsJacobiAt g (fun t => f (p.1, t))
      (fun t => curveVelocity (fun s => f (s, t)) p.1) p.2 := by
  let V : ∀ q : ℝ × ℝ, TangentSpace I (f q) :=
    fun q => curveVelocity (fun t => f (q.1, t)) q.2
  have hf' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ => f (q.1, q.2)) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf
  have hunit : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)).tangent 2
      (fun q : ℝ × ℝ => (⟨q.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) p := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_snd, by simpa using contMDiffAt_const⟩
  have hV : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun q => (⟨f q, V q⟩ : TangentBundle I M)) p := by
    have h := hf'.partial_mfderiv_apply (Φ := fun s t => f (s, t)) hunit (by simp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hcomm := covDerivAlong_surface_commutator g hf hV
  have hfirst : covDerivAlong g (fun s => f (s, p.2))
      (fun s => covDerivAlong g (fun t => f (s, t)) (fun t => V (s, t)) p.2) p.1 = 0 := by
    rw [covDerivAlong_congr_of_eventuallyEq g (fun s => f (s, p.2)) hzero]
    exact covDerivAlong_zero g _ _
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (by simp))
  have hc : Continuous (fun t : ℝ => (p.1, t)) := by fun_prop
  have hsymm : ∀ᶠ t in 𝓝 p.2,
      covDerivAlong g (fun s => f (s, t)) (fun s => V (s, t)) p.1 =
        covDerivAlong g (fun t => f (p.1, t))
          (fun t => curveVelocity (fun s => f (s, t)) p.1) t := by
    filter_upwards [hc.continuousAt.tendsto.eventually hnear] with t ht
    exact covDerivAlong_surface_velocity_comm g (f := f) (p := (p.1, t)) ht
  rw [hfirst, covDerivAlong_congr_of_eventuallyEq g (fun t => f (p.1, t)) hsymm,
    zero_sub] at hcomm
  change covDerivAlong g (fun t => f (p.1, t))
      (fun t => covDerivAlong g (fun t => f (p.1, t))
        (fun t => curveVelocity (fun s => f (s, t)) p.1) t) p.2 +
      riemannOp (LeviCivita g) (f p)
        (curveVelocity (fun s => f (s, p.2)) p.1)
        (curveVelocity (fun t => f (p.1, t)) p.2) (V p) = 0
  exact neg_eq_iff_add_eq_zero.mp hcomm

end DifferentialGeometry.Geometry.Riemannian.Variation
