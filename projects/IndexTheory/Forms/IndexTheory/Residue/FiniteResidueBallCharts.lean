import IndexTheory.Residue.NondegenerateZeroResidue
import IndexTheory.Topology.FinitePositiveOpenCharts

/-! # Disjoint actual residue balls for finite nondegenerate zero families -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Finite nondegenerate zeros admit disjoint positive buffered chart balls in
any prescribed neighborhoods. The exact angular residue is proved for each
actual chosen chart sphere and chart ball, with the original ambient metric. -/
theorem exists_pairwise_disjoint_residue_ballCharts
    {A : Type} [Finite A]
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (p : A → M) (hp : Function.Injective p)
    (Z : A → (x : M) → TangentSpace (𝓡 4) x)
    (hZ : ∀ a, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,Z a x⟩ : TangentBundle (𝓡 4) M)))
    (hz : ∀ a, Z a (p a) = 0)
    (hdet : ∀ a, LinearMap.det (VectorField.linearizationAtZero
      ((hZ a).mdifferentiableAt (by simp)) (hz a)).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 3) S3)
    (W : A → Set M) (hW : ∀ a, W a ∈ 𝓝 (p a)) :
    ∃ hi : ∀ a, VectorField.HasContinuousIsolatedZero (𝓡 4) (Z a) (p a),
    ∃ b : A → DifferentialGeometry.Topology.BallChart 4 (𝓡 4) M,
      (∀ a, (b a).chart 0 = p a) ∧
      (∀ a, (b a).chart '' closedBall (0 : E4) 2 ⊆ W a) ∧
      Pairwise (fun a d : A => Disjoint
        ((b a).chart '' closedBall (0 : E4) 2)
        ((b d).chart '' closedBall (0 : E4) 2)) ∧
      (∀ a x (hx : x ∈ (b a).chart.source), Orientation.map (Fin 4)
        (((b a).chart.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
            o.orientation ((b a).chart x)) ∧
    ∃ q : A → C^∞⟮𝓡 3, S3; 𝓡 4, M⟯,
      (∀ a x, q a x = (b a).chart x.val) ∧
    ∃ hne : ∀ a x, Z a (q a x) ≠ 0,
      ∀ a,
        integralTopForm σ (sphereOrientation 3 (by decide))
          (DifferentialForm.pullback
            (normalizeAlong g (q a) (fun x => Z a (q a x))
              ((hZ a).comp (q a).contMDiff) (hne a))
            (normalizeAlong g (q a) (fun x => Z a (q a x))
              ((hZ a).comp (q a).contMDiff) (hne a)).contMDiff (AngularForm.four g o)) +
        integralTopFormOn g o (EulerForm.four g o)
          ((b a).chart '' closedBall (0 : E4) 1) =
        (VectorField.index (𝓡 4) (Z a) (p a) (hi a) : ℝ) := by
  classical
  choose hi ρ hρ V Φ hcenter hpos R hR hRρ hnz hres using
    fun a => exists_residue_ball_of_nondegenerate_zero g o (Z a) (hZ a) (p a) (hz a) (hdet a) σ
  let U (a : A) : Opens E4 := ⟨ball (0 : E4) (ρ a),isOpen_ball⟩
  let q₀ (a : A) : C^∞⟮𝓡 4, U a; 𝓡 4, M⟯ :=
    ⟨(Subtype.val : V a → M) ∘ Φ a,contMDiff_subtype_val.comp (Φ a).contMDiff⟩
  obtain ⟨r,hr,b,hpoint,hbcenter,hsub,hdis,hbpos⟩ :=
    DifferentialGeometry.Topology.exists_pairwise_disjoint_positive_ballCharts_of_open_charts
      p hp U (fun a => mem_ball_self (hρ a)) V Φ hcenter
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation o hpos R hR W hW
  have hrρ (a : A) : r a < ρ a := (hr a).2.trans (hRρ a)
  have hmem (a : A) (x : E4) (hx : x ∈ closedBall (0 : E4) 1) : r a • x ∈ U a := by
    change ‖r a • x - 0‖ < ρ a
    rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (hr a).1]
    exact (mul_le_of_le_one_right (hr a).1.le (mem_closedBall_zero_iff.mp hx)).trans_lt (hrρ a)
  let q (a : A) : C^∞⟮𝓡 3, S3; 𝓡 4, M⟯ :=
    (q₀ a).comp (boundaryCoordinates (hr a).1 (hrρ a))
  have hq (a : A) (x : S3) : q a x = (b a).chart x.val := by
    exact (hpoint a x.val (hmem a x.val (sphere_subset_closedBall x.property))).symm
  have himage (a : A) : (b a).chart '' closedBall (0 : E4) 1 =
      q₀ a '' ((Subtype.val : U a → E4) ⁻¹' closedBall (0 : E4) (r a)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨r a • x,hmem a x hx⟩,?_,?_⟩
      · change ‖r a • x - 0‖ ≤ r a
        rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (hr a).1]
        exact mul_le_of_le_one_right (hr a).1.le (mem_closedBall_zero_iff.mp hx)
      · exact (hpoint a x (hmem a x hx)).symm
    · rintro ⟨x,hx,rfl⟩
      have hrne := (hr a).1.ne'
      have hv : (r a)⁻¹ • x.val ∈ closedBall (0 : E4) 1 := by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr a).1)]
        change ‖x.val - 0‖ ≤ r a at hx
        rw [sub_zero] at hx
        exact (inv_mul_le_one₀ (hr a).1).mpr hx
      refine ⟨(r a)⁻¹ • x.val,hv,?_⟩
      rw [hpoint a _ (hmem a _ hv)]
      exact congrArg (fun z : U a => (Φ a z).val) (Subtype.ext (smul_inv_smul₀ hrne x.val))
  have hne (a : A) : ∀ x : S3, Z a (q a x) ≠ 0 :=
    (hres a ⟨r a,(hr a).1,(hr a).2.le⟩).choose
  refine ⟨hi,b,hbcenter,hsub,hdis,hbpos,q,hq,hne,?_⟩
  intro a
  rw [himage a]
  exact (hres a ⟨r a,(hr a).1,(hr a).2.le⟩).choose_spec

end IndexTheory.Residue
