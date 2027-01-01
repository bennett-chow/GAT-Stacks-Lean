import Continuation.SignatureTensorMetrics.TensorMetric
import Continuation.SignatureMixedCurvature.Evaluation
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-! Regularity of the original tensor inner product for the given smooth metric. -/

noncomputable section
open Bundle Riemannian.Tensor
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem inner0S_eq_chart_contraction (g : SmoothRiemannianMetric I M)
    (a x : M) (hx : x ∈ (chartAt H a).source) (s : ℕ) (A B : Tensor0SSpace s I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner0S g x s A B =
      ∑ u : Fin s → Fin (Module.finrank ℝ E), ∑ v : Fin s → Fin (Module.finrank ℝ E),
        (∏ k, chartInvGramMatrix (I := I) a x (u k) (v k)) *
          A (fun k => chartLocalFrame (I := I) a (u k) x) *
          B (fun k => chartLocalFrame (I := I) a (v k) x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := trivializationAt E (TangentSpace I) a
  have hxe : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  let b := e.basisAt (Module.finBasis ℝ E) hxe
  have hb (i : Fin (Module.finrank ℝ E)) : b i = chartLocalFrame (I := I) a i x :=
    (chartLocalFrame_apply_of_mem_chart_source a hx i).symm
  have hinner (v w : TangentSpace I x) : inner ℝ v w = g.inner x v w := rfl
  have hi : MetricInverseInBasis g x b (chartInvGramMatrix (I := I) a x) := by
    intro i j
    have hleft := congrFun (congrFun (chartInvGramMatrix_mul_chartGramMatrix (I := I) a hx) i) j
    have hright := congrFun (congrFun (chartGramMatrix_mul_chartInvGramMatrix (I := I) a hx) i) j
    constructor
    · simpa only [Matrix.mul_apply, Matrix.one_apply, chartGramMatrix_apply, hinner, hb]
        using hleft
    · simpa only [Matrix.mul_apply, Matrix.one_apply, chartGramMatrix_apply, hinner, hb]
        using hright
  rw [inner0S_eq_coord g x s b _ hi]
  simp only [coordInner0S, tensor0SComponent, hb]

theorem contMDiffAt_inner0S {m : WithTop ℕ∞} [ENat.LEInfty m] {s : ℕ} {x₀ : M}
    (g : SmoothRiemannianMetric I M) (A B : ∀ x : M, Tensor0SSpace s I x)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (A x)) x₀)
    (hB : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (B x)) x₀) :
    ContMDiffAt I 𝓘(ℝ) m (fun x => inner0S g x s (A x) (B x)) x₀ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I) x₀
  have hbase : e.baseSet ∈ 𝓝 x₀ :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x₀)
  have hframe (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) m
        (fun x => TotalSpace.mk' E x (chartLocalFrame (I := I) x₀ i x)) x₀ :=
    ((contMDiffOn_chartLocalFrame (n := ∞) x₀ i).contMDiffAt hbase).of_le ENat.LEInfty.out
  have hinv (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) m (fun x => chartInvGramMatrix (I := I) x₀ x i j) x₀ :=
    ((contMDiffOn_chartInvGramMatrix_entry (n := ∞) x₀ i j).contMDiffAt hbase).of_le
      ENat.LEInfty.out
  have hsum : ContMDiffAt I 𝓘(ℝ) m
      (fun x => ∑ u : Fin s → Fin (Module.finrank ℝ E),
        ∑ v : Fin s → Fin (Module.finrank ℝ E),
          (∏ k, chartInvGramMatrix (I := I) x₀ x (u k) (v k)) *
            A x (fun k => chartLocalFrame (I := I) x₀ (u k) x) *
            B x (fun k => chartLocalFrame (I := I) x₀ (v k) x)) x₀ := by
    apply contMDiffAt_finsetSum
    intro u _
    apply contMDiffAt_finsetSum
    intro v _
    have hprod := contMDiffAt_finsetProd fun k (_ : k ∈ (Finset.univ : Finset (Fin s))) =>
      hinv (u k) (v k)
    exact (hprod.mul (TensorMultilinear.contMDiffAt_section_apply A hA
      (fun k => chartLocalFrame (I := I) x₀ (u k)) (fun k => hframe (u k)))).mul
        (TensorMultilinear.contMDiffAt_section_apply B hB
          (fun k => chartLocalFrame (I := I) x₀ (v k)) (fun k => hframe (v k)))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
  exact inner0S_eq_chart_contraction g x₀ x hx s (A x) (B x)


/-- The original tensor inner product preserves the common regularity of its sections. -/
theorem contMDiff_inner0S {m : WithTop ℕ∞} [ENat.LEInfty m] {s : ℕ}
    (g : SmoothRiemannianMetric I M) (A B : ∀ x : M, Tensor0SSpace s I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (A x)))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (B x))) :
    ContMDiff I 𝓘(ℝ) m (fun x => inner0S g x s (A x) (B x)) :=
  fun _ => contMDiffAt_inner0S g A B hA.contMDiffAt hB.contMDiffAt

/-- The original squared tensor norm is smooth, including at the zero section. -/
theorem contMDiff_normSq0S {m : WithTop ℕ∞} [ENat.LEInfty m] {s : ℕ}
    (g : SmoothRiemannianMetric I M) (A : ∀ x : M, Tensor0SSpace s I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (A x))) :
    ContMDiff I 𝓘(ℝ) m (fun x => normSq0S g x s (A x)) :=
  contMDiff_inner0S g A A hA hA

end DifferentialGeometry.Tensor0SBundle
