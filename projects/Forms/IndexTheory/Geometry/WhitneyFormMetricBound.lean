import IndexTheory.Geometry.WhitneyFormEmbedding
import IndexTheory.Geometry.MetricFormPairing
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import DifferentialGeometry.Geometry.Metric.CompactDerivative

/-!
# Metric comparison for the Whitney embedding of forms

Through the Whitney embedding of a compact Riemannian manifold, the chart norms of the trivial
bundle and the metric norms of forms are uniformly comparable in both directions: the projection,
inclusion and restriction maps are uniformly bounded between the two.
-/
noncomputable section
open Set Filter Function Manifold Bundle
open DifferentialGeometry
open scoped Topology ContDiff Manifold

namespace IndexTheory

/-! ### Metric control of the Whitney form embedding (APS step A2.4)

The fibre norms of `Λᵏ T*_xM = E [⋀^Fin k]→L[ℝ] ℝ` are raw model-space norms. The embedding
`ι_x : Λᵏ T*_xM → Λᵏ V*` is uniformly bounded with respect to the *metric* norm
`|α|_g = √⟨α, α⟩_g` (`metricExteriorInnerAt`): `‖ι_x α‖ ≤ C |α|_g` with `C` independent of `x`.
So bounds on form-valued kernels in metric norms become bounds on their Whitney transfers. -/

section MetricBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- In a `g`-orthonormal basis, `g(u, u)` is the sum of the squared coordinates of `u`. -/
theorem metricInner_self_eq_sum_repr_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (u : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x u u = ∑ j, b.repr u j ^ 2 := by
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]

omit [FiniteDimensional ℝ E] in
theorem abs_repr_le_sqrt_metricInner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (u : TangentSpace 𝓘(ℝ, E) x)
    (j : ι) : |b.repr u j| ≤ √(g.inner x u u) := by
  apply Real.abs_le_sqrt
  rw [metricInner_self_eq_sum_repr_sq g x b hb u]
  exact Finset.single_le_sum (f := fun j => b.repr u j ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- **Evaluation bound in metric norms.** For a `k`-covector `α` at `x` and vectors `u₁, …, u_k`,
`|α(u)| ≤ ∏ |uᵢ|_g · √(dᵏ · k! · ⟨α, α⟩_g)`, where `d` is the size of a `g`-orthonormal basis. -/
theorem abs_apply_le_metricExteriorInnerAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) {k : ℕ}
    (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ) (u : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    |α u| ≤ (∏ i, √(g.inner x (u i) (u i))) *
      √((Fintype.card ι : ℝ) ^ k * (k.factorial * metricExteriorInnerAt g x α α)) := by
  have hu : u = fun i => ∑ j, b.repr (u i) j • b j := funext fun i => (b.sum_repr (u i)).symm
  have hexp : α u = ∑ r : Fin k → ι, (∏ i, b.repr (u i) (r i)) * α (fun i => b (r i)) := by
    conv_lhs => rw [hu]
    rw [α.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [α.map_smul_univ (fun i => b.repr (u i) (r i)) (fun i => b (r i)), smul_eq_mul]
  have hfac := factorial_mul_metricExteriorInnerAt g x b hb α α
  have hcard : (∑ _r : Fin k → ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) ^ k := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hsq : (∑ r : Fin k → ι, |α (fun i => b (r i))| ^ 2) =
      k.factorial * metricExteriorInnerAt g x α α := by
    rw [hfac]
    exact Finset.sum_congr rfl fun r _ => by rw [sq_abs, sq]
  have hprod : 0 ≤ ∏ i, √(g.inner x (u i) (u i)) :=
    Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  rw [hexp]
  calc |∑ r : Fin k → ι, (∏ i, b.repr (u i) (r i)) * α (fun i => b (r i))|
      ≤ ∑ r : Fin k → ι, |(∏ i, b.repr (u i) (r i)) * α (fun i => b (r i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin k → ι, (∏ i, √(g.inner x (u i) (u i))) * |α (fun i => b (r i))| := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
            fun i _ => abs_repr_le_sqrt_metricInner g x b hb (u i) (r i)) (abs_nonneg _)
    _ = (∏ i, √(g.inner x (u i) (u i))) * ∑ r : Fin k → ι, 1 * |α (fun i => b (r i))| := by
        rw [Finset.mul_sum]
        simp only [one_mul]
    _ ≤ (∏ i, √(g.inner x (u i) (u i))) *
          (√(∑ _r : Fin k → ι, (1 : ℝ) ^ 2) * √(∑ r : Fin k → ι, |α (fun i => b (r i))| ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hprod
    _ = (∏ i, √(g.inner x (u i) (u i))) *
          √((Fintype.card ι : ℝ) ^ k * (k.factorial * metricExteriorInnerAt g x α α)) := by
        rw [hcard, hsq, ← Real.sqrt_mul (by positivity)]

end MetricBasis

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

omit [FiniteDimensional ℝ E] in
private theorem sqrt_metricInner_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) (c : ℝ)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    √(g.inner p (c • v) (c • v)) = |c| * √(g.inner p v v) := by
  have h : g.inner p (c • v) (c • v) = c ^ 2 * g.inner p v v := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

omit [FiniteDimensional ℝ E] in
private theorem continuousOn_source_tangentMap_r :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin W.n) × EuclideanSpace ℝ (Fin W.n) =>
      (TotalSpace.mk' E (W.r p.1) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) 𝓘(ℝ, E) W.r p.1 p.2) :
        TangentBundle 𝓘(ℝ, E) M)) (W.U ×ˢ univ) := by
  have htr := (W.smoothOn_r.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_tangentMapWithin
    le_rfl W.isOpen_U.uniqueMDiffOn
  have hv : Continuous (fun p : EuclideanSpace ℝ (Fin W.n) × EuclideanSpace ℝ (Fin W.n) =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin W.n)) p.1 p.2 :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) (EuclideanSpace ℝ (Fin W.n)))) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n))).symm.continuous
  apply (htr.comp hv.continuousOn (fun p hp => hp.1)).congr
  intro p hp
  dsimp only [comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_mem_nhds (W.isOpen_U.mem_nhds hp.1)]

omit [FiniteDimensional ℝ E] in
/-- **`P_x = dr_{e x}` is uniformly bounded into the metric norm:** `|P_x w|_g ≤ A ‖w‖`. -/
theorem exists_sqrt_metricInner_P_le [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : M) (w : EuclideanSpace ℝ (Fin W.n)),
      √(g.inner x (W.P x w) (W.P x w)) ≤ A * ‖w‖ := by
  let V := EuclideanSpace ℝ (Fin W.n)
  let f : V × V → ℝ := fun p => √(g.inner (W.r p.1)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) W.r p.1 p.2) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) W.r p.1 p.2))
  have hsrc : ContinuousOn (fun p : V × V =>
      (TotalSpace.mk' E (W.r p.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) W.r p.1 p.2) :
        TangentBundle 𝓘(ℝ, E) M)) (W.U ×ˢ univ) :=
    W.continuousOn_source_tangentMap_r
  have hS : IsCompact (range W.e) := isCompact_range W.smooth_e.continuous
  have hc : ContinuousOn f (range W.e ×ˢ Metric.closedBall (0 : V) 1) :=
    (((DifferentialGeometry.metricQuad_cont g).sqrt.comp_continuousOn hsrc).mono
      (fun p hp => ⟨W.range_subset hp.1, mem_univ _⟩)).congr (fun p _ => rfl)
  obtain ⟨B, hB⟩ :=
    ((hS.prod (isCompact_closedBall (0 : V) 1)).image_of_continuousOn hc).isBounded.exists_norm_le
  have hf (x : M) (v : V) (hv : ‖v‖ ≤ 1) : f (W.e x, v) ≤ max B 0 := by
    have h := hB (f (W.e x, v)) (mem_image_of_mem f
      (show (W.e x, v) ∈ range W.e ×ˢ Metric.closedBall (0 : V) 1 from
        ⟨mem_range_self x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hP (x : M) (w : V) : √(g.inner x (W.P x w) (W.P x w)) = f (W.e x, w) := by
    change √(g.inner x (W.P x w) (W.P x w)) = √(g.inner (W.r (W.e x)) (W.P x w) (W.P x w))
    rw [W.r_e x]
  refine ⟨max B 0, le_max_right _ _, fun x w => ?_⟩
  by_cases hw : w = 0
  · have h1 : g.inner x (W.P x w) (W.P x w) = 0 := by
      have h0 : W.P x w = 0 := by rw [hw, map_zero]
      rw [h0]
      exact (g.inner x).map_zero₂ _
    rw [h1, Real.sqrt_zero, hw, norm_zero, mul_zero]
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : V := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn, inv_mul_cancel₀ hwn.ne']
  have hwv : w = ‖w‖ • v := by simp [v, smul_smul, hwn.ne']
  calc √(g.inner x (W.P x w) (W.P x w))
      = ‖w‖ * √(g.inner x (W.P x v) (W.P x v)) := by
        conv_lhs => rw [hwv]
        rw [map_smul]
        exact (sqrt_metricInner_smul g x ‖w‖ (W.P x v)).trans (by rw [abs_of_pos hwn])
    _ = ‖w‖ * f (W.e x, v) := by rw [hP]
    _ ≤ ‖w‖ * max B 0 := mul_le_mul_of_nonneg_left (hf x v hv.le) hwn.le
    _ = max B 0 * ‖w‖ := mul_comm _ _

/-- **Uniform metric bound for the Whitney form embedding.** There is `C` such that for every
`x` and every `k`-covector `α` at `x`, `‖ι_x α‖ ≤ C · √⟨α, α⟩_g`. -/
theorem exists_norm_ι_le [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (α : E [⋀^Fin k]→L[ℝ] ℝ),
      ‖W.ι k x α‖ ≤ C * √(metricExteriorInnerAt g x α α) := by
  obtain ⟨A, hA, hPA⟩ := W.exists_sqrt_metricInner_P_le g
  let d : ℝ := Module.finrank ℝ E
  refine ⟨A ^ k * √(d ^ k * k.factorial), by positivity, fun x α => ?_⟩
  obtain ⟨b, hb⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x))) : ℝ) = d := by
    rw [Fintype.card_fin]
    rfl
  refine ContinuousAlternatingMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) fun m => ?_
  have hev : W.ι k x α m = α (fun i => W.P x (m i)) := rfl
  rw [hev, Real.norm_eq_abs]
  have h := abs_apply_le_metricExteriorInnerAt g x b hb α (fun i => W.P x (m i))
  rw [hcard] at h
  refine h.trans ?_
  have hprod : (∏ i, √(g.inner x (W.P x (m i)) (W.P x (m i)))) ≤ A ^ k * ∏ i, ‖m i‖ := by
    calc (∏ i, √(g.inner x (W.P x (m i)) (W.P x (m i)))) ≤ ∏ i, A * ‖m i‖ :=
          Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => hPA x (m i)
      _ = A ^ k * ∏ i, ‖m i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsplit : √(d ^ k * (k.factorial * metricExteriorInnerAt g x α α)) =
      √(d ^ k * k.factorial) * √(metricExteriorInnerAt g x α α) := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  rw [hsplit]
  calc (∏ i, √(g.inner x (W.P x (m i)) (W.P x (m i)))) *
        (√(d ^ k * k.factorial) * √(metricExteriorInnerAt g x α α))
      ≤ (A ^ k * ∏ i, ‖m i‖) * (√(d ^ k * k.factorial) * √(metricExteriorInnerAt g x α α)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = A ^ k * √(d ^ k * k.factorial) * √(metricExteriorInnerAt g x α α) * ∏ i, ‖m i‖ := by
        ring

end Data
end Whitney

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

/-- **Uniform metric bound for the Whitney restriction.** There is `C` such that for every `x` and
every `β ∈ Λᵏ V*`, `|ρ_x β|_g ≤ C ‖β‖`, where `ρ_x β = β ∘ de_x`. -/
theorem exists_sqrt_metricExteriorInnerAt_ρ_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ),
      √(metricExteriorInnerAt g x (W.ρ k x β) (W.ρ k x β)) ≤ C * ‖β‖ := by
  obtain ⟨Cj, hCj⟩ := DifferentialGeometry.Geometry.exists_metric_mfderiv_bound g
    (W.smooth_e.of_le (by simp))
  let d : ℝ := Module.finrank ℝ E
  refine ⟨√(d ^ k) * (Cj : ℝ) ^ k, by positivity, fun x β => ?_⟩
  obtain ⟨b, hb⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x
  have hfac := factorial_mul_metricExteriorInnerAt g x b hb (W.ρ k x β) (W.ρ k x β)
  have hJb : ∀ i, ‖W.J x (b i)‖ ≤ Cj := fun i => by
    have h := hCj x (b i)
    have h1 : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    rw [hb i i, h1, Real.sqrt_one, mul_one] at h
    exact h
  have hterm : ∀ j : Fin k → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
      W.ρ k x β (fun i => b (j i)) * W.ρ k x β (fun i => b (j i)) ≤ (‖β‖ * (Cj : ℝ) ^ k) ^ 2 := by
    intro j
    have h1 : |W.ρ k x β (fun i => b (j i))| ≤ ‖β‖ * (Cj : ℝ) ^ k := by
      have hev : W.ρ k x β (fun i => b (j i)) = β (fun i => W.J x (b (j i))) := rfl
      rw [hev, ← Real.norm_eq_abs]
      refine (β.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ∏ i, ‖W.J x (b (j i))‖ ≤ ∏ _i : Fin k, (Cj : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hJb (j i))
        _ = (Cj : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum : (∑ j : Fin k → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
      W.ρ k x β (fun i => b (j i)) * W.ρ k x β (fun i => b (j i))) ≤
        d ^ k * (‖β‖ * (Cj : ℝ) ^ k) ^ 2 := by
    calc _ ≤ ∑ _j : Fin k → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
          (‖β‖ * (Cj : ℝ) ^ k) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = d ^ k * (‖β‖ * (Cj : ℝ) ^ k) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
  have h0 := metricExteriorInnerAt_self_nonneg g x (W.ρ k x β)
  have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  have hq : metricExteriorInnerAt g x (W.ρ k x β) (W.ρ k x β) ≤
      (√(d ^ k) * (Cj : ℝ) ^ k * ‖β‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc metricExteriorInnerAt g x (W.ρ k x β) (W.ρ k x β)
        ≤ k.factorial * metricExteriorInnerAt g x (W.ρ k x β) (W.ρ k x β) :=
          le_mul_of_one_le_left h0 hk1
      _ ≤ d ^ k * (‖β‖ * (Cj : ℝ) ^ k) ^ 2 := hfac ▸ hsum
      _ = d ^ k * ((Cj : ℝ) ^ k) ^ 2 * ‖β‖ ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hq).trans (Real.sqrt_sq (by positivity)).le

end Data
end Whitney

end IndexTheory
