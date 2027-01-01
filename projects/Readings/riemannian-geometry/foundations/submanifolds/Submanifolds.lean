import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import DifferentialGeometry.Topology.Embedding.Lift
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Embeddings, the smooth map test and a returning curve

Companion to the Foundations of Riemannian Geometry.
Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

The codomain of a parametrization carries its given topology throughout.
In the example the two components are rational on the entire real line.
-/

noncomputable section
open Set Function Filter Manifold
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Topology.Manifold

namespace EmbeddedSlices

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {e : M → N}

theorem open_sets (he : IsSmoothEmbedding I J ∞ e) (U : Set M) :
    IsOpen U ↔ ∃ V : Set N, IsOpen V ∧ e ⁻¹' V = U :=
  he.isEmbedding.isInducing.isOpen_iff

theorem test_immersion (he : IsImmersion I J ∞ e) (g : P → M) :
    ContMDiff K I ∞ g ↔ Continuous g ∧ ContMDiff K J ∞ (e ∘ g) :=
  ContMDiff.iff_comp_isImmersion he

theorem test_embedding (he : IsSmoothEmbedding I J ∞ e) (g : P → M) :
    ContMDiff K I ∞ g ↔ ContMDiff K J ∞ (e ∘ g) := by
  rw [test_immersion he.isImmersion g]
  exact ⟨And.right, fun h => ⟨he.isEmbedding.continuous_iff.mpr h.continuous, h⟩⟩

theorem factorization (he : IsSmoothEmbedding I J ∞ e) {g : P → N}
    (hg : ContMDiff K J ∞ g) (h : range g ⊆ range e) :
    ∃! k : P → M, ContMDiff K I ∞ k ∧ e ∘ k = g := by
  refine ⟨he.lift g h, ⟨he.contMDiff_lift hg h, funext (he.comp_lift h)⟩, ?_⟩
  intro k hk
  funext x
  exact he.isEmbedding.injective ((congrFun hk.2 x).trans (he.comp_lift h x).symm)

theorem same_image (he : IsSmoothEmbedding I J ∞ e) {g : P → N}
    (hg : IsSmoothEmbedding K J ∞ g) (h : range e = range g) :
    ∃ a : M → P, ∃ b : P → M, ContMDiff I K ∞ a ∧ ContMDiff K I ∞ b ∧
      g ∘ a = e ∧ e ∘ b = g ∧ LeftInverse b a ∧ RightInverse b a := by
  obtain ⟨a, ⟨ha, ea⟩, _⟩ := factorization hg he.contMDiff h.le
  obtain ⟨b, ⟨hb, eb⟩, _⟩ := factorization he hg.contMDiff h.ge
  refine ⟨a, b, ha, hb, ea, eb, ?_, ?_⟩
  · intro x
    exact he.isEmbedding.injective ((congrFun eb (a x)).trans (congrFun ea x))
  · intro y
    exact hg.isEmbedding.injective ((congrFun ea (b y)).trans (congrFun eb y))

theorem compact_embedding [CompactSpace M] [T2Space N]
    (he : IsImmersion I J ∞ e) (hi : Injective e) :
    IsSmoothEmbedding I J ∞ e :=
  ⟨he, (he.contMDiff.continuous.isClosedEmbedding hi).isEmbedding⟩

theorem dimension [FiniteDimensional ℝ F]
    (he : IsImmersion I J ∞ e) (p : M) :
    Module.finrank ℝ E ≤ Module.finrank ℝ F :=
  LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv I J e p : E →L[ℝ] F).toLinearMap) (he.mfderiv_injective (by simp) p)

section Finite

variable [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem criterion (he : ContMDiff I J ∞ e) :
    IsSmoothEmbedding I J ∞ e ↔
      (∀ p, Injective (mfderiv I J e p)) ∧ Topology.IsEmbedding e := by
  exact ⟨fun h => ⟨h.isImmersion.mfderiv_injective (by simp), h.isEmbedding⟩,
    fun h => ⟨isImmersion_of_injective_mfderiv (by simp) he h.1, h.2⟩⟩

theorem retract (he : ContMDiff I J ∞ e) {r : N → M} (hr : ContMDiff J I ∞ r)
    (h : LeftInverse r e) : IsSmoothEmbedding I J ∞ e := by
  refine (criterion he).mpr ⟨fun p => ?_, ?_⟩
  · have hc := mfderiv_comp p (hr (e p) |>.mdifferentiableAt (by simp))
      (he p |>.mdifferentiableAt (by simp))
    rw [h.comp_eq_id, mfderiv_id] at hc
    exact (ContinuousLinearMap.leftInverse_of_comp hc.symm).injective
  · have hi : Topology.IsEmbedding (r ∘ e) := h.comp_eq_id.symm ▸ Topology.IsEmbedding.id
    exact .of_comp he.continuous hr.continuous hi

end Finite

theorem graph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E × F) ∞ (fun x => (x, f x)) :=
  retract (contDiff_id.prodMk hf).contMDiff contDiff_fst.contMDiff (fun _ => rfl)


section Example

/-- An injective parametrization whose ends both accumulate at the point with parameter zero. -/
def loop (t : ℝ) : ℝ × ℝ := (t / (1 + t ^ 4), t ^ 2 / (1 + t ^ 4))

theorem smooth_loop : ContDiff ℝ ∞ loop := by
  unfold loop
  have h : ContDiff ℝ ∞ (fun x : ℝ => 1 + x ^ 4) := by fun_prop
  have hd : ∀ x : ℝ, 1 + x ^ 4 ≠ 0 := fun _ => by positivity
  exact (contDiff_id.div h hd).prodMk ((contDiff_id.pow 2).div h hd)

theorem parameter (t : ℝ) : (loop t).2 = t * (loop t).1 := by
  simp [loop, sq, mul_div_assoc]

theorem injective_loop : Injective loop := by
  intro s t eq
  by_cases h : (loop t).1 = 0
  · have h' : (loop s).1 = 0 := by rw [eq, h]
    have hz (x : ℝ) : (loop x).1 = 0 ↔ x = 0 := by
      have hd : 1 + x ^ 4 ≠ 0 := by positivity
      simp only [loop, div_eq_zero_iff, hd, or_false]
    exact ((hz s).mp h').trans ((hz t).mp h).symm
  apply mul_right_cancel₀ h
  calc
    s * (loop t).1 = s * (loop s).1 := by rw [eq]
    _ = (loop s).2 := (parameter s).symm
    _ = t * (loop t).1 := by rw [eq, parameter]

/-- Velocity of the returning curve in the standard basis of the plane. -/
def velocity (t : ℝ) : ℝ × ℝ :=
  ((1 - 3 * t ^ 4) / (1 + t ^ 4) ^ 2, 2 * t * (1 - t ^ 4) / (1 + t ^ 4) ^ 2)

theorem derivative_loop (t : ℝ) : HasDerivAt loop (velocity t) t := by
  have ht := hasDerivAt_id' t
  have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 4) (4 * t ^ 3) t := by
    simpa using (ht.pow 4).const_add (1 : ℝ)
  have h : 1 + t ^ 4 ≠ 0 := by positivity
  have hx : HasDerivAt (fun x : ℝ => x / (1 + x ^ 4))
      ((1 - 3 * t ^ 4) / (1 + t ^ 4) ^ 2) t := by
    convert (ht.div hd h) using 1
    ring
  have hy : HasDerivAt (fun x : ℝ => x ^ 2 / (1 + x ^ 4))
      (2 * t * (1 - t ^ 4) / (1 + t ^ 4) ^ 2) t := by
    convert ((ht.pow 2).div hd h) using 1
    simp
    ring
  exact hx.prodMk hy

theorem nonzero_velocity (t : ℝ) : velocity t ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hd : (1 + t ^ 4) ^ 2 ≠ 0 := by positivity
  simp only [velocity, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, hd, or_false] at h1 h2
  rcases mul_eq_zero.mp h2 with hz | hz
  · have : t = 0 := by linarith
    subst t
    norm_num at h1
  · linarith

theorem immersion_loop : IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ loop := by
  apply isImmersion_of_injective_mfderiv (by simp) smooth_loop.contMDiff
  intro t
  rw [mfderiv_eq_fderiv, (derivative_loop t).hasFDerivAt.fderiv]
  intro u v h
  let a : ℝ := u
  let b : ℝ := v
  change a • velocity t = b • velocity t at h
  have hz : (a - b) • velocity t = 0 := by rw [sub_smul, h, sub_self]
  have he : a = b := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (nonzero_velocity t))
  exact he

theorem reciprocal (s : ℝ) :
    loop s⁻¹ = (s ^ 3 / (1 + s ^ 4), s ^ 2 / (1 + s ^ 4)) := by
  by_cases h : s = 0
  · simp [loop, h]
  have hd : 1 + s ^ 4 ≠ 0 := by positivity
  have he : 1 + s⁻¹ ^ 4 ≠ 0 := by positivity
  ext <;> simp only [loop] <;> field_simp <;> ring

theorem returns :
    Tendsto (loop ∘ fun s : ℝ => s⁻¹) (𝓝[>] 0) (𝓝 (loop 0)) := by
  let g (s : ℝ) := (s ^ 3 / (1 + s ^ 4), s ^ 2 / (1 + s ^ 4))
  have hg : Continuous g := by
    unfold g
    have hn : ∀ s : ℝ, 1 + s ^ 4 ≠ 0 := fun _ => by positivity
    fun_prop (disch := apply hn)
  have h : (loop ∘ fun s : ℝ => s⁻¹) = g := funext reciprocal
  have he : loop 0 = g 0 := by simp [loop, g]
  rw [h, he]
  exact tendsto_nhdsWithin_of_tendsto_nhds (hg.tendsto 0)

theorem not_embedding : ¬ Topology.IsEmbedding loop := by
  intro h
  have small : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] 0) (𝓝 0) := h.tendsto_nhds_iff.mpr returns
  have large : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  obtain ⟨s, hs, ht⟩ := ((small.eventually (gt_mem_nhds zero_lt_one)).and
    (large.eventually (eventually_ge_atTop 1))).exists
  exact (not_lt_of_ge ht) hs

theorem distinction :
    Injective loop ∧ IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ loop ∧
      ¬ IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ loop :=
  ⟨injective_loop, immersion_loop, fun h => not_embedding h.isEmbedding⟩

end Example

end EmbeddedSlices
