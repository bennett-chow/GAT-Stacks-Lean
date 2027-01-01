import Continuation.SignatureJacobiJets.All
/-! Consumers of the original covariant jets, including a nonzero-curvature obstruction. -/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open VolumeComparison CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    covDerivAlong g (radialCurve g p x)
      (fun t => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) t) 0 = 0 ∧
    covDerivAlong g (radialCurve g p x)
      (fun t => covDerivAlong g (radialCurve g p x)
        (fun s => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) s) t) 0 =
      -riemannOp (LeviCivita g) p w x x :=
  ⟨radialJacobiField_second_covariant_derivative_eq_zero g p x w,
    radialJacobiField_third_covariant_derivative g p x w⟩

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    (hR : riemannOp (LeviCivita g) p w x x ≠ 0) :
    covDerivAlong g (radialCurve g p x)
      (fun t => covDerivAlong g (radialCurve g p x)
        (fun s => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) s) t) 0 ≠ 0 := by
  intro hz
  have h := (radialJacobiField_third_covariant_derivative g p x w).symm.trans hz
  exact hR (neg_eq_zero.mp h)

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    covDerivAlong g (radialCurve g p x)
      (fun t => covDerivAlong g (radialCurve g p x)
        (fun s => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x (-w)) s) t) 0 =
      riemannOp (LeviCivita g) p w x x := by
  have h := radialJacobiField_third_covariant_derivative g p x (-w)
  have hr := congrArg
    (fun A : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p => A x x)
    ((riemannOp (LeviCivita g) p).toLinearMap.map_neg (show TangentSpace I p from w))
  exact h.trans ((congrArg Neg.neg hr).trans (neg_neg _))

example (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hJ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s => (⟨γ s, J s⟩ : TangentBundle I M)) t)
    (hJac : ∀ᶠ s in 𝓝 t, Variation.IsJacobiAt g γ J s) (hz : J t = 0) :
    covDerivAlong g γ
      (fun s => covDerivAlong g γ (fun r => covDerivAlong g γ J r) s) t +
      riemannOp (LeviCivita g) (γ t) (covDerivAlong g γ J t)
        (Variation.curveVelocity γ t) (Variation.curveVelocity γ t) = 0 :=
  eq_neg_iff_add_eq_zero.mp
    (Variation.jacobi_third_covariant_derivative_of_eq_zero g γ J hγ hJ hJac hz)

example (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivAlong g γ (fun s => (-3 : ℝ) • V s) t =
      (-3 : ℝ) • covDerivAlong g γ V t :=
  covDerivAlong_smul g γ (-3) V t
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p x w : Fin 0 → ℝ) :
    covDerivAlong g (radialCurve g p x)
      (fun t => covDerivAlong g (radialCurve g p x)
        (fun s => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) s) t) 0 =
      -riemannOp (LeviCivita g) p w x x :=
  radialJacobiField_third_covariant_derivative g p x w
