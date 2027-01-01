import IndexTheory.Geometry.CollarForms
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

/-!
# Cartan's formula along a product collar

The tangent trivializations of `Y × ℝ` are products of those of the factors, local
representatives of forms in product charts, and the exterior derivative as the derivative of the
local representative. For a form `w` on `Y × ℝ` with `Y` boundaryless, the time derivative of its
slices is `slice_t(ι_{∂t} dw) + d_Y slice_t(ι_{∂t} w)`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section ProductTrivialization
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- **The tangent trivialization of `Y × ℝ` is the product of the factor trivializations**
(on the chart domain): the `E`-component is the trivialization of `Y`, the time component
is unchanged. -/
theorem tangentTrivialization_prod (y₀ : Y) (t₀ : ℝ) (y : Y) (t : ℝ)
    (hy : y ∈ (chartAt H y₀).source) (v : E × ℝ) :
    (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) (y₀, t₀)
        (⟨(y, t), v⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ))).2 =
      ((trivializationAt E (TangentSpace I) y₀ (⟨y, v.1⟩ : TangentBundle I Y)).2, v.2) := by
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  change fderivWithin ℝ (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, t₀) ∘
      (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y, t)).symm) (range (I.prod 𝓘(ℝ, ℝ)))
      (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y, t) (y, t)) v =
    (fderivWithin ℝ (extChartAt I y₀ ∘ (extChartAt I y).symm) (range I)
      (extChartAt I y y) v.1, v.2)
  have hfun : (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, t₀) ∘ (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y, t)).symm) =
      Prod.map (extChartAt I y₀ ∘ (extChartAt I y).symm) id := by
    rw [extChartAt_prod, extChartAt_prod]
    funext q
    simp
    rfl
  have hpt : extChartAt (I.prod 𝓘(ℝ, ℝ)) (y, t) (y, t) = (extChartAt I y y, t) := by
    rw [extChartAt_prod]
    simp
  have hrange : range (I.prod 𝓘(ℝ, ℝ)) = range I ×ˢ (univ : Set ℝ) := by
    rw [ModelWithCorners.range_prod]
    simp
  have hmem : extChartAt I y y ∈ ((extChartAt I y).symm ≫ extChartAt I y₀).source := by
    simp only [PartialEquiv.trans_source, mem_inter_iff, mem_preimage]
    refine ⟨mem_extChartAt_target y, ?_⟩
    rw [PartialEquiv.left_inv _ (mem_extChartAt_source y)]
    rw [extChartAt_source]
    exact hy
  have hdiff : DifferentiableWithinAt ℝ (extChartAt I y₀ ∘ (extChartAt I y).symm) (range I)
      (extChartAt I y y) :=
    ((contDiffWithinAt_ext_coord_change (n := ∞) y₀ y hmem).differentiableWithinAt
      (by simp))
  have hF : HasFDerivWithinAt (Prod.map (extChartAt I y₀ ∘ (extChartAt I y).symm) id)
      ((fderivWithin ℝ (extChartAt I y₀ ∘ (extChartAt I y).symm) (range I)
        (extChartAt I y y)).prodMap (ContinuousLinearMap.id ℝ ℝ))
      (range I ×ˢ (univ : Set ℝ)) (extChartAt I y y, t) :=
    HasFDerivWithinAt.prodMap (extChartAt I y y, t)
      (hdiff.hasFDerivWithinAt.mono (fun z (hz : z ∈ Prod.fst '' (range I ×ˢ (univ : Set ℝ))) => by
        obtain ⟨q, hq, rfl⟩ := hz
        exact hq.1))
      ((hasFDerivAt_id t).hasFDerivWithinAt)
  have huniq : UniqueDiffWithinAt ℝ (range I ×ˢ (univ : Set ℝ)) (extChartAt I y y, t) :=
    (I.uniqueDiffWithinAt_image).prod uniqueDiffWithinAt_univ
  rw [hfun, hpt, hrange, hF.fderivWithin huniq]
  rfl

end Collar

end ProductTrivialization

section FlatCartan
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem c7_removeNth_succ_cons {α : Type*} {n : ℕ} (a : α) (w : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    (j.succ).removeNth (Fin.cons a w : Fin (n + 2) → α) = Fin.cons a (j.removeNth w) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

private theorem c7_fderiv_apply_const {k : ℕ} (R : E × ℝ → (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ)
    {z : E × ℝ} (hR : DifferentiableAt ℝ R z) (X : Fin k → E × ℝ) (dz : E × ℝ) :
    fderiv ℝ (fun z' => R z' X) z dz = fderiv ℝ R z dz X := by
  have h := fderiv_continuousAlternatingMap_apply_apply (g := fun i (_ : E × ℝ) => X i) hR
    (fun i => differentiableAt_const _) dz
  rw [h]
  simp

/-- **Flat Cartan identity with the coordinate field `∂_t`.** For a differentiable
`(k+1)`-form-valued map `R` on `E × ℝ` and tangential vectors `u`,
`(dR)(∂_t, u) = ∂_t R(u) − Σ_j (-1)^j ∂_{u_j} R(∂_t, u without j)`, i.e.
`ι_{∂_t} dR = ∂_t R − d(ι_{∂_t} R)` on tangential vectors. -/
theorem extDeriv_cons_time {k : ℕ} (R : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) (a : E) (s : ℝ)
    (hR : DifferentiableAt ℝ R (a, s)) (u : Fin (k + 1) → E) :
    extDeriv R (a, s) (Fin.cons ((0 : E), (1 : ℝ)) (fun i => (u i, (0 : ℝ)))) =
      fderiv ℝ R (a, s) ((0 : E), (1 : ℝ)) (fun i => (u i, (0 : ℝ))) -
        ∑ j : Fin (k + 1), (-1) ^ j.val • fderiv ℝ R (a, s) (u j, (0 : ℝ))
          (Fin.cons ((0 : E), (1 : ℝ)) (fun i => (j.removeNth u i, (0 : ℝ)))) := by
  rw [extDeriv_apply hR, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero,
    Fin.cons_succ, Fin.val_succ, c7_removeNth_succ_cons, c7_fderiv_apply_const R hR]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ, mul_neg_one, neg_smul]
  rfl

end Collar

end FlatCartan

section LocalRepresentatives
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The local representative of a form in the chart at `x₀`. -/
def localRep {k : ℕ} (α : DifferentialForm IM M k) (x₀ : M) : EM → EM [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
      (Bundle.Trivial M ℝ)) x₀ ⟨(extChartAt IM x₀).symm y, α ((extChartAt IM x₀).symm y)⟩).2

theorem localRep_apply {k : ℕ} (α : DifferentialForm IM M k) (x₀ : M) (y : EM) :
    localRep α x₀ y = (α ((extChartAt IM x₀).symm y)).compContinuousLinearMap
      ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ ((extChartAt IM x₀).symm y)) :=
  DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply (IM := IM) (M := M) k x₀
    ((extChartAt IM x₀).symm y) (α ((extChartAt IM x₀).symm y))

/-- At the centre of its own chart, the local representative is the form itself. -/
theorem localRep_center {k : ℕ} (α : DifferentialForm IM M k) (x₀ : M) :
    localRep α x₀ (extChartAt IM x₀ x₀) = α x₀ := by
  rw [localRep_apply, PartialEquiv.left_inv _ (mem_extChartAt_source x₀)]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source HM x₀)]
  exact tangentCoordChange_self (I := IM) (mem_extChartAt_source x₀)

/-- At the centre of a chart, `dα` is the flat exterior derivative of the local representative. -/
theorem exteriorDerivative_eq_extDeriv_localRep [BoundarylessManifold IM M] {k : ℕ}
    (α : DifferentialForm IM M k) (x₀ : M) :
    DifferentialForm.exteriorDerivative α x₀ =
      extDeriv (localRep α x₀) (extChartAt IM x₀ x₀) := by
  have h := DifferentialForm.exteriorDerivative_localRepresentation α
    (mem_extChartAt_source (I := IM) x₀)
    (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x₀))
  unfold localRep
  rw [← h]
  have hc := localRep_center (DifferentialForm.exteriorDerivative α) x₀
  rw [localRep_apply, PartialEquiv.left_inv _ (mem_extChartAt_source x₀)] at hc
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  exact hc.symm

end Collar

end LocalRepresentatives

section CollarRelations
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

omit [IsManifold I ∞ Y] in
theorem mem_prod_chart_source {y₀ y : Y} {t₀ s : ℝ} (hy : y ∈ (chartAt H y₀).source) :
    ((y, s) : Y × ℝ) ∈ (chartAt (ModelProd H ℝ) ((y₀, t₀) : Y × ℝ)).source := by
  rw [prodChartedSpace_chartAt]
  exact ⟨hy, by simp⟩

/-- The inverse tangent trivialization of `Y × ℝ` is the product of the factor ones. -/
theorem prod_symmL (y₀ : Y) (t₀ : ℝ) (y : Y) (s : ℝ) (hy : y ∈ (chartAt H y₀).source)
    (a : E) (r : ℝ) :
    (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) ((y₀, t₀) : Y × ℝ)).symmL ℝ
        ((y, s) : Y × ℝ) (a, r) =
      (((trivializationAt E (TangentSpace I) y₀).symmL ℝ y a : E), r) := by
  have hb : ((y, s) : Y × ℝ) ∈
      (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) ((y₀, t₀) : Y × ℝ)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_prod_chart_source hy
  have hbY : y ∈ (trivializationAt E (TangentSpace I) y₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hy
  rw [Bundle.Trivialization.symmL_apply _ hb, Bundle.Trivialization.symmL_apply _ hbY]
  have hT : (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) ((y₀, t₀) : Y × ℝ)
      (⟨(y, s), (((trivializationAt E (TangentSpace I) y₀).symm y a : E), r)⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ))).2 = (a, r) := by
    rw [tangentTrivialization_prod y₀ t₀ y s hy]
    simp only
    rw [Bundle.Trivialization.apply_mk_symm _ hbY]
  conv_lhs => rw [← hT]
  exact Bundle.Trivialization.symm_apply_apply_mk _ hb _

omit [IsManifold I ∞ Y] in
theorem prod_extChartAt_symm (y₀ : Y) (t₀ : ℝ) (z : E × ℝ) :
    (extChartAt (I.prod 𝓘(ℝ, ℝ)) ((y₀, t₀) : Y × ℝ)).symm z =
      ((extChartAt I y₀).symm z.1, z.2) := by
  rw [extChartAt_prod]
  simp

omit [IsManifold I ∞ Y] in
theorem prod_extChartAt_apply (y₀ : Y) (t₀ : ℝ) (p : Y × ℝ) :
    extChartAt (I.prod 𝓘(ℝ, ℝ)) ((y₀, t₀) : Y × ℝ) p = (extChartAt I y₀ p.1, p.2) := by
  rw [extChartAt_prod]
  simp

/-- Local representative of a form on the product in a product chart. -/
theorem localRep_prod {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y₀ : Y) (s₀ : ℝ)
    {a : E} (ha : a ∈ (extChartAt I y₀).target) (s : ℝ) :
    localRep w ((y₀, s₀) : Y × ℝ) (a, s) =
      (w ((extChartAt I y₀).symm a, s)).compContinuousLinearMap
        (((trivializationAt E (TangentSpace I) y₀).symmL ℝ ((extChartAt I y₀).symm a)).prodMap
          (ContinuousLinearMap.id ℝ ℝ)) := by
  have hy : (extChartAt I y₀).symm a ∈ (chartAt H y₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I y₀).map_target ha
  rw [localRep_apply, prod_extChartAt_symm]
  congr 1
  refine ContinuousLinearMap.ext fun v => ?_
  exact prod_symmL y₀ s₀ _ s hy v.1 v.2

end Collar

end CollarRelations

section CollarCartan
open Set Filter
open scoped Manifold ContDiff Topology

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem c10_symmL_self (y : Y) (v : E) :
    (trivializationAt E (TangentSpace I) y).symmL ℝ y v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H y)]
  exact tangentCoordChange_self (I := I) (mem_extChartAt_source y)

omit [FiniteDimensional ℝ E] in
private theorem c10_localRep_differentiableAt {k : ℕ}
    (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y : Y) (t s : ℝ) :
    DifferentiableAt ℝ (localRep w ((y, t) : Y × ℝ)) (extChartAt I y y, s) := by
  have hmem : ((y, s) : Y × ℝ) ∈ (extChartAt (I.prod 𝓘(ℝ, ℝ)) ((y, t) : Y × ℝ)).source := by
    rw [extChartAt_source]
    exact mem_prod_chart_source (mem_chart_source H y)
  have ht := (extChartAt (I.prod 𝓘(ℝ, ℝ)) ((y, t) : Y × ℝ)).map_source hmem
  rw [prod_extChartAt_apply] at ht
  have hc := DifferentialForm.localRep_contDiffOn w ((y, t) : Y × ℝ)
  exact ((hc.contDiffAt ((isOpen_extChartAt_target _).mem_nhds ht)).differentiableAt
    (by simp))

omit [FiniteDimensional ℝ E] in
private theorem c10_localRep_differentiableAt_Y {k : ℕ} (α : DifferentialForm I Y k) (y : Y) :
    DifferentiableAt ℝ (localRep α y) (extChartAt I y y) := by
  have hc := DifferentialForm.localRep_contDiffOn α y
  exact ((hc.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
    (mem_extChartAt_target y))).differentiableAt (by simp))

omit [FiniteDimensional ℝ E] in
private theorem c10_fderiv_apply_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (R : F → (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ)
    {z : F} (hR : DifferentiableAt ℝ R z) (X : Fin k → E × ℝ) (dz : F) :
    fderiv ℝ (fun z' => R z' X) z dz = fderiv ℝ R z dz X := by
  have h := fderiv_continuousAlternatingMap_apply_apply (g := fun i (_ : F) => X i) hR
    (fun i => differentiableAt_const _) dz
  rw [h]
  simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Y] [I.Boundaryless] in
private theorem c10_fderiv_slice {k : ℕ} (R : E × ℝ → (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ) (a₀ : E) (t : ℝ)
    (hR : DifferentiableAt ℝ R (a₀, t)) (X : Fin k → E × ℝ) (h : E) :
    fderiv ℝ (fun a => R (a, t) X) a₀ h = fderiv ℝ R (a₀, t) (h, (0 : ℝ)) X := by
  have hF : HasFDerivAt (fun z => R z X) (fderiv ℝ (fun z => R z X) (a₀, t)) (a₀, t) :=
    (hR.continuousAlternatingMap_apply (fun _ => differentiableAt_const _)).hasFDerivAt
  have hc := hF.comp a₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) a₀ t)
  rw [show (fun a => R (a, t) X) = (fun z => R z X) ∘ (fun a => (a, t)) from rfl, hc.fderiv]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  exact c10_fderiv_apply_const R hR X _

omit [FiniteDimensional ℝ E] in
/-- **Cartan's formula along the collar.** The time derivative of the tangential part of a form
`w` on `Y × ℝ` is the tangential part of `ι_{∂_t} dw` plus `d_Y` of the tangential part of
`ι_{∂_t} w`: `∂_t (w|_t) = (ι_{∂_t} dw)|_t + d_Y((ι_{∂_t} w)|_t)`. -/
theorem hasDerivAt_slice_apply {k : ℕ} (w : DifferentialForm (I.prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1))
    (y : Y) (t : ℝ) (u : Fin (k + 1) → TangentSpace I y) :
    HasDerivAt (fun s => slice s w y u)
      (slice t (normal (DifferentialForm.exteriorDerivative w)) y u +
        DifferentialForm.exteriorDerivative (slice t (normal w)) y u) t := by
  set a₀ : E := extChartAt I y y with ha₀def
  set R := localRep w ((y, t) : Y × ℝ) with hRdef
  have ha₀ : a₀ ∈ (extChartAt I y).target := mem_extChartAt_target y
  have hsymm : (extChartAt I y).symm a₀ = y := extChartAt_to_inv y
  have hRd : ∀ s, DifferentiableAt ℝ R (a₀, s) := fun s => c10_localRep_differentiableAt w y t s
  -- the slice is the local representative evaluated on fixed vectors
  have hA : (fun s => slice s w y u) = fun s => R (a₀, s) (fun i => ((u i : E), (0 : ℝ))) := by
    funext s
    rw [slice_apply_apply, hRdef, localRep_prod w y t ha₀ s, hsymm]
    erw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact Prod.ext (c10_symmL_self (I := I) y (u i)).symm rfl
  -- time derivative of the local representative
  have hB : HasDerivAt (fun s => R (a₀, s) (fun i => ((u i : E), (0 : ℝ))))
      (fderiv ℝ R (a₀, t) ((0 : E), (1 : ℝ)) (fun i => ((u i : E), (0 : ℝ)))) t := by
    have hF : HasFDerivAt (fun z => R z (fun i => ((u i : E), (0 : ℝ))))
        (fderiv ℝ (fun z => R z (fun i => ((u i : E), (0 : ℝ)))) (a₀, t)) (a₀, t) :=
      ((hRd t).continuousAlternatingMap_apply (fun _ => differentiableAt_const _)).hasFDerivAt
    have hp : HasDerivAt (fun s : ℝ => (a₀, s)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t a₀).prodMk (hasDerivAt_id' t)
    have h := hF.comp_hasDerivAt t hp
    rw [c10_fderiv_apply_const R (hRd t)] at h
    exact h
  -- the normal part of `dw`
  have hC : slice t (normal (DifferentialForm.exteriorDerivative w)) y u =
      fderiv ℝ R (a₀, t) ((0 : E), (1 : ℝ)) (fun i => ((u i : E), (0 : ℝ))) -
        ∑ j : Fin (k + 1), (-1) ^ j.val • fderiv ℝ R (a₀, t) ((u j : E), (0 : ℝ))
          (Fin.cons ((0 : E), (1 : ℝ)) (fun i => ((j.removeNth u i : E), (0 : ℝ)))) := by
    rw [slice_apply_apply, normal_apply]
    erw [ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [exteriorDerivative_eq_extDeriv_localRep, prod_extChartAt_apply]
    exact extDeriv_cons_time R a₀ t (hRd t) (fun i => (u i : E))
  -- `d_Y` of the slice of the normal part
  have hD : DifferentialForm.exteriorDerivative (slice t (normal w)) y u =
      ∑ j : Fin (k + 1), (-1) ^ j.val • fderiv ℝ R (a₀, t) ((u j : E), (0 : ℝ))
          (Fin.cons ((0 : E), (1 : ℝ)) (fun i => ((j.removeNth u i : E), (0 : ℝ)))) := by
    rw [exteriorDerivative_eq_extDeriv_localRep]
    refine (extDeriv_apply (c10_localRep_differentiableAt_Y (slice t (normal w)) y)
      (fun i => (u i : E))).trans ?_
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    have hev : (fun a => localRep (slice t (normal w)) y a (j.removeNth u)) =ᶠ[𝓝 a₀]
        (fun a => R (a, t) (Fin.cons ((0 : E), (1 : ℝ))
          (fun i => ((j.removeNth u i : E), (0 : ℝ))))) := by
      filter_upwards [(isOpen_extChartAt_target y).mem_nhds ha₀] with a ha
      rw [localRep_apply]
      erw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [slice_apply_apply, normal_apply]
      erw [ContinuousAlternatingMap.curryLeft_apply_apply]
      rw [hRdef, localRep_prod w y t ha t]
      erw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Prod.ext (map_zero ((trivializationAt E (TangentSpace I) y).symmL ℝ
          ((extChartAt I y).symm a))).symm rfl
      · rfl
    exact (congrArg (fun L : E →L[ℝ] ℝ => L (u j)) hev.fderiv_eq).trans (c10_fderiv_slice R a₀ t (hRd t) _ _)
  rw [hA, hC, hD, sub_add_cancel]
  exact hB

end Collar

end CollarCartan

end IndexTheory
