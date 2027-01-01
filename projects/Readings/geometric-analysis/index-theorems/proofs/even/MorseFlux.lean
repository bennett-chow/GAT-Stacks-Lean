import LocalFlux
import IndexTheory.Residue.NondegenerateZeroResidue
import IndexTheory.Topology.FinitePositiveOpenCharts
import IndexTheory.Residue.FiniteResidueBallCharts
import IndexTheory.Topology.SmoothDomainMorseField
import IndexTheory.Residue.SmoothDomainMorseResidues
import IndexTheory.Geometry.CompactFieldLocalization
import IndexTheory.Geometry.PuncturedInnerField
import IndexTheory.Geometry.EulerIntegral4
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import IndexTheory.Geometry.CompactChernGaussBonnet
import IndexTheory.Integration.EulerCurvatureIntegral
import IndexTheory.Topology.BoundaryFrontierHomeomorph
import IndexTheory.Skeleton.Targets
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

set_option maxHeartbeats 1800000

/-! Generalization of the corresponding IndexTheory arguments in the pinned Forms source. -/

/-! # Disjoint actual residue balls for finite nondegenerate zero families -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Finite nondegenerate zeros admit disjoint positive buffered chart balls in
any prescribed neighborhoods. The exact angular residue is proved for each
actual chosen chart sphere and chart ball, with the original ambient metric. -/
theorem exists_pairwise_disjoint_residue_ballCharts_general
    {A : Type} [Finite A]
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (p : A → M) (hp : Function.Injective p)
    (Z : A → (x : M) → TangentSpace (𝓡 (n+1)) x)
    (hZ : ∀ a, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun x => (⟨x,Z a x⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hz : ∀ a, Z a (p a) = 0)
    (hdet : ∀ a, LinearMap.det (VectorField.linearizationAtZero
      ((hZ a).mdifferentiableAt (by simp)) (hz a)).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 n) SN)
    (W : A → Set M) (hW : ∀ a, W a ∈ 𝓝 (p a)) :
    ∃ hi : ∀ a, VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) (Z a) (p a),
    ∃ b : A → DifferentialGeometry.Topology.BallChart (n+1) (𝓡 (n+1)) M,
      (∀ a, (b a).chart 0 = p a) ∧
      (∀ a, (b a).chart '' closedBall (0 : EN) 2 ⊆ W a) ∧
      Pairwise (fun a d : A => Disjoint
        ((b a).chart '' closedBall (0 : EN) 2)
        ((b d).chart '' closedBall (0 : EN) 2)) ∧
      (∀ a x (hx : x ∈ (b a).chart.source), Orientation.map (Fin (n+1))
        (((b a).chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation =
            o.orientation ((b a).chart x)) ∧
    ∃ q : A → C^∞⟮𝓡 n, SN; 𝓡 (n+1), M⟯,
      (∀ a x, q a x = (b a).chart x.val) ∧
    ∃ hne : ∀ a x, Z a (q a x) ≠ 0,
      ∀ a,
        integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
          (DifferentialForm.pullback
            (normalizeAlong g (q a) (fun x => Z a (q a x))
              ((hZ a).comp (q a).contMDiff) (hne a))
            (normalizeAlong g (q a) (fun x => Z a (q a x))
              ((hZ a).comp (q a).contMDiff) (hne a)).contMDiff Ω.angular) +
        integralTopFormOn g o Ω.baseForm
          ((b a).chart '' closedBall (0 : EN) 1) =
        (VectorField.index (𝓡 (n+1)) (Z a) (p a) (hi a) : ℝ) := by
  classical
  choose hi ρ hρ V Φ hcenter hpos R hR hRρ hnz hres using
    fun a => exists_residue_ball_of_nondegenerate_zero_general g o Ω (Z a) (hZ a) (p a) (hz a) (hdet a) σ
  let U (a : A) : Opens EN := ⟨ball (0 : EN) (ρ a),isOpen_ball⟩
  let q₀ (a : A) : C^∞⟮𝓡 (n+1), U a; 𝓡 (n+1), M⟯ :=
    ⟨(Subtype.val : V a → M) ∘ Φ a,contMDiff_subtype_val.comp (Φ a).contMDiff⟩
  obtain ⟨r,hr,b,hpoint,hbcenter,hsub,hdis,hbpos⟩ :=
    DifferentialGeometry.Topology.exists_pairwise_disjoint_positive_ballCharts_of_open_charts
      p hp U (fun a => mem_ball_self (hρ a)) V Φ hcenter
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation o hpos R hR W hW
  have hrρ (a : A) : r a < ρ a := (hr a).2.trans (hRρ a)
  have hmem (a : A) (x : EN) (hx : x ∈ closedBall (0 : EN) 1) : r a • x ∈ U a := by
    change ‖r a • x - 0‖ < ρ a
    rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (hr a).1]
    exact (mul_le_of_le_one_right (hr a).1.le (mem_closedBall_zero_iff.mp hx)).trans_lt (hrρ a)
  let q (a : A) : C^∞⟮𝓡 n, SN; 𝓡 (n+1), M⟯ :=
    (q₀ a).comp (boundaryCoordinates_general (hr a).1 (hrρ a))
  have hq (a : A) (x : SN) : q a x = (b a).chart x.val := by
    exact (hpoint a x.val (hmem a x.val (sphere_subset_closedBall x.property))).symm
  have himage (a : A) : (b a).chart '' closedBall (0 : EN) 1 =
      q₀ a '' ((Subtype.val : U a → EN) ⁻¹' closedBall (0 : EN) (r a)) := by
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
      have hv : (r a)⁻¹ • x.val ∈ closedBall (0 : EN) 1 := by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr a).1)]
        change ‖x.val - 0‖ ≤ r a at hx
        rw [sub_zero] at hx
        exact (inv_mul_le_one₀ (hr a).1).mpr hx
      refine ⟨(r a)⁻¹ • x.val,hv,?_⟩
      rw [hpoint a _ (hmem a _ hv)]
      exact congrArg (fun z : U a => (Φ a z).val) (Subtype.ext (smul_inv_smul₀ hrne x.val))
  have hne (a : A) : ∀ x : SN, Z a (q a x) ≠ 0 :=
    (hres a ⟨r a,(hr a).1,(hr a).2.le⟩).choose
  refine ⟨hi,b,hbcenter,hsub,hdis,hbpos,q,hq,hne,?_⟩
  intro a
  rw [himage a]
  exact (hres a ⟨r a,(hr a).1,(hr a).2.le⟩).choose_spec

end IndexTheory.Residue
end

/-! # Actual Morse residue balls in a compact smooth domain -/
noncomputable section
open Bundle Set Filter Manifold Metric Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.MetricUnitTangent
open IndexTheory

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {K : Set M} (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)

/-- The actual induced-metric outward Morse gradient admits disjoint interior
residue balls. Each sphere carries its true normalized field, whose angular
integral plus the ball base integral equals the independent local index.
These same local indices sum to the rational homological Euler characteristic. -/
theorem exists_outward_gradient_residue_ballCharts_general
    (hK : IsCompact K) (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o) (σ : SmoothRiemannianMetric (𝓡 n) SN) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∃ f : C^∞⟮𝓡∂ (n+1), K; ℝ⟯,
    ∃ V : (x : K) → TangentSpace (𝓡∂ (n+1)) x,
      V = gradientFun (C.inducedMetric g) f ∧
    ∃ _ : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)),
      (∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1)) (V x) < 0) ∧
    ∃ hfinite : {x | V x = 0}.Finite,
    ∃ Z : (p : hfinite.toFinset) → (x : M) → TangentSpace (𝓡 (n+1)) x,
    ∃ hZ : ∀ p, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun x => (⟨x,Z p x⟩ : TangentBundle (𝓡 (n+1)) M)),
    ∃ hi : ∀ p, VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) (Z p) p.val.val,
    ∃ b : hfinite.toFinset → BallChart (n+1) (𝓡 (n+1)) M,
      (∀ p, (b p).chart 0 = p.val.val) ∧
      (∀ p, (b p).chart '' closedBall (0 : EN) 2 ⊆ interior K) ∧
      (∀ p x, x ∈ (b p).chart '' closedBall (0 : EN) 2 → ∀ hx : x ∈ K,
        Z p x = mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) ⟨x,hx⟩ (V ⟨x,hx⟩)) ∧
      Pairwise (fun p q : hfinite.toFinset => Disjoint
        ((b p).chart '' closedBall (0 : EN) 2)
        ((b q).chart '' closedBall (0 : EN) 2)) ∧
      (∀ p x (hx : x ∈ (b p).chart.source), Orientation.map (Fin (n+1))
        (((b p).chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation =
            o.orientation ((b p).chart x)) ∧
    ∃ q : hfinite.toFinset → C^∞⟮𝓡 n, SN; 𝓡 (n+1), M⟯,
      (∀ p x, q p x = (b p).chart x.val) ∧
    ∃ hne : ∀ p x, Z p (q p x) ≠ 0,
      (∀ p,
        integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
          (DifferentialForm.pullback
            (normalizeAlong g (q p) (fun x => Z p (q p x))
              ((hZ p).comp (q p).contMDiff) (hne p))
            (normalizeAlong g (q p) (fun x => Z p (q p x))
              ((hZ p).comp (q p).contMDiff) (hne p)).contMDiff Ω.angular) +
        integralTopFormOn g o Ω.baseForm
          ((b p).chart '' closedBall (0 : EN) 1) =
        (VectorField.index (𝓡 (n+1)) (Z p) p.val.val (hi p) : ℝ)) ∧
      Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (∑ p : hfinite.toFinset, VectorField.index (𝓡 (n+1)) (Z p) p.val.val (hi p)) =
        Homology.eulerChar ℚ (TopCat.of K) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  classical
  obtain ⟨f,V,hgrad,hV,hout,hfinite,Z,hZ,hiZ,hp,hdet,hgerm,hhom,hχ⟩ :=
    C.exists_outward_gradient_ambient_indices_eq_eulerChar hK g
  let W (p : hfinite.toFinset) : Set M :=
    {x | ∀ hx : x ∈ K, Z p x =
      mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) ⟨x,hx⟩ (V ⟨x,hx⟩)} ∩ interior K
  have hW (p : hfinite.toFinset) : W p ∈ 𝓝 p.val.val :=
    (hgerm p).and (isOpen_interior.mem_nhds (hp p))
  have hinj : Function.Injective (fun p : hfinite.toFinset => p.val.val) := by
    intro p q he
    exact Subtype.ext (Subtype.ext he)
  obtain ⟨hi,b,hcenter,hsub,hdis,hpos,q,hq,hne,hres⟩ :=
    IndexTheory.Residue.exists_pairwise_disjoint_residue_ballCharts_general g o Ω
      (fun p : hfinite.toFinset => p.val.val) hinj Z hZ (fun p => (hiZ p).zero) hdet σ W hW
  refine ⟨f,V,hgrad,hV,hout,hfinite,Z,hZ,hi,b,hcenter,?_,?_,hdis,hpos,q,hq,hne,hres,hhom,?_⟩
  · intro p x hx
    exact (hsub p hx).2
  · intro p x hx hxK
    exact (hsub p hx).1 hxK
  · exact hχ

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end

/-! # Angular form formula for compact smooth domains -/
noncomputable section
open Bundle Manifold Set Metric Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {K : Set M}

/-- The normalized angular integral formula for a compact smooth domain. The Euler characteristic is independently
defined by rational singular homology, whose finiteness is also proved. -/
theorem normalizedAngular_integral_domain
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (Homology.eulerChar ℚ (TopCat.of K) : ℝ) =
      integralTopFormOn g o Ω.baseForm K +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff Ω.angular) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  classical
  let σ : SmoothRiemannianMetric (𝓡 n) SN := Geometry.roundMetric
  obtain ⟨f,V,hgrad,hV,hout,hfinite,Z,hZ,hi,c,hcenter,hbuffer,hagree,hdisj,hpos,q,hq,hZne,hres,hhom,hχ⟩ :=
    C.exists_outward_gradient_residue_ballCharts_general hK g o Ω σ
  refine ⟨hhom,?_⟩
  have hinside (a : hfinite.toFinset) :
      (c a).chart '' closedBall (0 : EN) 1 ⊆ interior K :=
    (image_mono (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))).trans (hbuffer a)
  let P := K \ ⋃ a : hfinite.toFinset, (c a).chart '' ball (0 : EN) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp
    (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
  have hne (x : P) : V ⟨x.val,x.property.1⟩ ≠ 0 := by
    intro hx
    let a : hfinite.toFinset := ⟨⟨x.val,x.property.1⟩,hfinite.mem_toFinset.mpr hx⟩
    apply x.property.2
    exact mem_iUnion.mpr ⟨a,⟨0,mem_ball_self (by norm_num),hcenter a⟩⟩
  let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
  let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ (n+1)) P)
    (u.contMDiff.comp boundaryInclusion_contMDiff) Ω.angular
  have hlocal := AngularForm.integral_euler_add_normal_eq_sum_field_residues_general
    C hK g o Ω c hdisj hinside
    (fun a z => hpos a z.val ((c a).sphere_subset_source z.property)) σ V hV hout hne
  have hsum : (∑ a : hfinite.toFinset,
      (integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
        (DifferentialForm.pullback (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a)
          (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a).contMDiff
          (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) +
      integralTopFormOn g o Ω.baseForm ((c a).chart '' closedBall (0 : EN) 1))) =
      (Homology.eulerChar ℚ (TopCat.of K) : ℝ) := by
    calc
      _ = ∑ a : hfinite.toFinset, (VectorField.index (𝓡 (n+1)) (Z a) a.val.val (hi a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        let F := C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a
        let s : C^∞⟮𝓡 n, SN; 𝓡∂ (n+1), P⟯ :=
          ⟨fun z => (F z).val.val,
            boundaryInclusion_contMDiff.comp (_root_.contMDiff_subtype_val.comp F.contMDiff)⟩
        let q' : C^∞⟮𝓡 n, SN; 𝓡 (n+1), M⟯ :=
          ⟨fun z => (s z).val,D.contMDiff_subtype_val.comp s.contMDiff⟩
        have hqq : q' = q a := by
          apply ContMDiffMap.ext
          intro z
          exact (hq a z).symm
        have heq (z : SN) :
            mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M)
              ⟨(s z).val,(s z).property.1⟩ (V ⟨(s z).val,(s z).property.1⟩) = Z a (q' z) := by
          apply (hagree a (q' z) ?_ (s z).property.1).symm
          exact ⟨z.val,closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)
            (sphere_subset_closedBall z.property),rfl⟩
        obtain ⟨hne',hnorm⟩ := C.normalizedSubdomainField_inner_eq_ambient hK.isClosed g c hdisj hinside
          a V hV hne (Z a) (hZ a) heq
        have hmap : u.comp s = normalizeAlong g (q a) (fun z => Z a (q a z))
            ((hZ a).comp (q a).contMDiff) (hZne a) := by
          change u.comp s = normalizeAlong g q' (fun z => Z a (q' z))
            ((hZ a).comp q'.contMDiff) hne' at hnorm
          refine hnorm.trans ?_
          apply ContMDiffMap.ext
          intro z
          apply Subtype.ext
          change (⟨q' z,(Real.sqrt (g.inner (q' z) (Z a (q' z)) (Z a (q' z))))⁻¹ • Z a (q' z)⟩ :
            TangentBundle (𝓡 (n+1)) M) =
              ⟨q a z,(Real.sqrt (g.inner (q a z) (Z a (q a z)) (Z a (q a z))))⁻¹ • Z a (q a z)⟩
          rw [DFunLike.congr_fun hqq z]
        have hform : DifferentialForm.pullback F F.contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β) =
            DifferentialForm.pullback
              (normalizeAlong g (q a) (fun z => Z a (q a z))
                ((hZ a).comp (q a).contMDiff) (hZne a))
              (normalizeAlong g (q a) (fun z => Z a (q a z))
                ((hZ a).comp (q a).contMDiff) (hZne a)).contMDiff Ω.angular := by
          dsimp only [β]
          rw [← DifferentialForm.pullback_comp,← DifferentialForm.pullback_comp]
          change DifferentialForm.pullback (u.comp s) (u.comp s).contMDiff Ω.angular = _
          rw [hmap]
        rw [hform]
        exact hres a
      _ = _ := by exact_mod_cast hχ
  exact (hlocal.trans hsum).symm

end IndexTheory
end

/-! # Integral of a transgressed form on a closed oriented manifold -/
noncomputable section
open Set Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {n : ℕ} [NeZero n]
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [CompactSpace M]

private def wholeSpaceAtlasN : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) (univ : Set M) := by
  classical
  have hcharts (x : (univ : Set M)) :=
    Topology.exists_positiveChart_of_mem_open (n := (n+1)) isOpen_univ x.property
  choose φ hφ hsub hpos using hcharts
  exact ⟨φ,hφ,fun x y hy => iff_of_true (mem_univ y) (hpos x y hy).le⟩

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On an oriented compact smooth manifold without boundary, the transgressed form integrates to the independently defined rational-homology Euler
characteristic. Finiteness of this homology is a conclusion. Empty and
disconnected manifolds are allowed. -/
theorem normalizedAngular_integral_closed
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o) :
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
      integralTopForm g o Ω.baseForm =
        (Homology.eulerChar ℚ (TopCat.of M) : ℝ) := by
  let C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) (univ : Set M) := wholeSpaceAtlasN
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace (univ : Set M) := isCompact_iff_compactSpace.mp isCompact_univ
  let _ : IsEmpty (BoundaryManifold (𝓡∂ (n+1)) (univ : Set M)) := ⟨fun x => by
    have hx := (C.boundaryFrontierHomeomorph isClosed_univ x).property
    simp only [frontier_univ,mem_empty_iff_false] at hx⟩
  obtain ⟨hfin,hχ⟩ := normalizedAngular_integral_domain C isCompact_univ g o Ω
  refine ⟨(Homology.finiteHomologyType_iff_of_homeomorph ℚ
    (X := TopCat.of (univ : Set M)) (Y := TopCat.of M) (Homeomorph.Set.univ M)).mp hfin,?_⟩
  have he := Homology.eulerChar_eq_of_homeomorph ℚ
    (X := TopCat.of (univ : Set M)) (Y := TopCat.of M) (Homeomorph.Set.univ M)
  rw [he] at hχ
  simpa only [integralTopForm,integral_of_isEmpty,add_zero,integralTopFormOn,
    Measure.restrict_univ] using hχ.symm

end IndexTheory
end
