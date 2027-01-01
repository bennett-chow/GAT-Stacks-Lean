import IndexTheory.DeRham.DeRhamHomNatural
import IndexTheory.DeRham.DeRhamStarShaped
import IndexTheory.DeRham.DeRhamTheoremStarShaped
import IndexTheory.DeRham.BredonInduction

/-! # The logical skeleton of the de Rham theorem

`IsDeRhamIso I N` says that the de Rham homomorphism `deRhamHom k : H^k_dR(N) → H^k_smooth(N; ℝ)`
(integration over smooth singular simplices) is bijective in every degree.

Inputs:
* (H1) star-shaped open sets of `E` are de Rham — proved (`deRhamHom_bijective_of_starConvex`);
  the empty set is handled here (`isDeRhamIso_of_isEmpty`);
* (H2) `MayerVietorisStep I N`: for open `U, V ⊆ N`, if `U`, `V`, `U ⊓ V` are de Rham, so is
  `U ⊔ V` — a hypothesis (smooth singular Mayer–Vietoris, compatibility of connecting maps,
  five lemma);
* (H3) `DisjointUnionStep I N`: countable (`ℕ`-indexed) disjoint unions of de Rham open sets are
  de Rham — a hypothesis;
* (H4) Bredon's induction principle — proved (`bredon_induction`).

Results: (i) invariance under diffeomorphisms (`IsDeRhamIso.of_diffeomorph`); (ii) every open
subset of a finite-dimensional `E` is de Rham (`isDeRhamIso_opens_normedSpace`); (iii) every open
subset of `M` inside a chart domain is de Rham, by transport along the chart
(`chartDiffeomorph`, `isDeRhamIso_of_subset_chartAt`); (iv) finite unions of such sets and compact
manifolds are de Rham (`isDeRhamIso_biSup_of_subset_chartAt`, `isDeRhamIso_of_compactSpace`,
`deRhamTheorem_of_compactSpace`).
-/

noncomputable section

open Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

/-! ### The property and the remaining inputs -/

section Defs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H]

/-- The de Rham homomorphism `H^k_dR(N) → H^k_smooth(N; ℝ)` is bijective in every degree. -/
def IsDeRhamIso (I : ModelWithCorners ℝ E H) (N : Type w) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] : Prop :=
  ∀ k, Function.Bijective (deRhamHom (I := I) (M := N) k)

/-- **(H2)** The Mayer–Vietoris step for open subsets of `N`: if `U`, `V` and `U ⊓ V` are de Rham,
then so is `U ⊔ V`. -/
def MayerVietorisStep (I : ModelWithCorners ℝ E H) (N : Type w) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] : Prop :=
  ∀ U V : Opens N, IsDeRhamIso I U → IsDeRhamIso I V → IsDeRhamIso I (U ⊓ V : Opens N) →
    IsDeRhamIso I (U ⊔ V : Opens N)

/-- **(H3)** Countable disjoint unions of open subsets of `N`: if each of the pairwise disjoint
open sets `U i` is de Rham, then so is their union. -/
def DisjointUnionStep (I : ModelWithCorners ℝ E H) (N : Type w) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] : Prop :=
  ∀ U : ℕ → Opens N, Pairwise (Disjoint on U) → (∀ i, IsDeRhamIso I (U i)) →
    IsDeRhamIso I (⨆ i, U i : Opens N)

end Defs

/-! ### The empty manifold -/

section Empty

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

theorem subsingleton_deRhamCohomology_of_isEmpty [IsEmpty N] (k : ℕ) :
    Subsingleton (deRhamCohomology (IM := I) (M := N) k) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := N) k c
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := N) k d
  congr 1
  exact Subtype.ext (ContMDiffSection.ext fun x => isEmptyElim x)

omit [IsManifold I ∞ N] [BoundarylessManifold I N] in
theorem subsingleton_smoothSingularCohomology_of_isEmpty [IsEmpty N] (k : ℕ) :
    Subsingleton (smoothSingularCohomology I N k) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective (I := I) (M := N) k c
  obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective (I := I) (M := N) k d
  congr 1
  exact Subtype.ext (funext fun σ => isEmptyElim (σ.1 ⟨0, zero_mem_stdSimplexAff k⟩))

/-- The empty manifold is de Rham: both cohomologies vanish. -/
theorem isDeRhamIso_of_isEmpty [IsEmpty N] : IsDeRhamIso I N := by
  intro k
  have := subsingleton_deRhamCohomology_of_isEmpty I (N := N) k
  have := subsingleton_smoothSingularCohomology_of_isEmpty I (N := N) k
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end Empty

section OpensEq

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

/-- Transport of the property along an equality of open subsets. -/
theorem IsDeRhamIso.of_opens_eq {U V : Opens N} (h : U = V) (hU : IsDeRhamIso I U) :
    IsDeRhamIso I V := by
  subst h
  exact hU

end OpensEq

/-! ### (i) Invariance under diffeomorphisms -/

section Diffeo

variable {EM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type v} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type v} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type w} [TopologicalSpace N] [ChartedSpace HN N]
  {EP : Type u} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type v} [TopologicalSpace HP] {K : ModelWithCorners ℝ EP HP}
  {P : Type w} [TopologicalSpace P] [ChartedSpace HP P]

theorem smoothCochainPullbackHom_comp (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) :
    smoothCochainPullbackHom (g ∘ f) (hg.comp hf) =
      smoothCochainPullbackHom g hg ≫ smoothCochainPullbackHom f hf := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem smoothCochainPullbackHom_id :
    smoothCochainPullbackHom (id : M → M) (contMDiff_id (I := I)) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem smoothCohomologyPullback_comp_apply (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) (k : ℕ) (c : smoothSingularCohomology K P k) :
    smoothCohomologyPullback (g ∘ f) (hg.comp hf) k c =
      smoothCohomologyPullback f hf k (smoothCohomologyPullback g hg k c) := by
  have h := HomologicalComplex.homologyMap_comp (φ := smoothCochainPullbackHom g hg)
    (ψ := smoothCochainPullbackHom f hf) (i := k)
  rw [← smoothCochainPullbackHom_comp] at h
  exact congrArg (fun φ => φ.hom c) h

theorem smoothCohomologyPullback_eq_self_of_eq_id {φ : M → M} (hφ : ContMDiff I I ∞ φ)
    (h : ∀ x, φ x = x) (k : ℕ) (c : smoothSingularCohomology I M k) :
    smoothCohomologyPullback φ hφ k c = c := by
  obtain rfl : φ = id := funext h
  have e := HomologicalComplex.homologyMap_id (K := smoothCochainComplex I M) (i := k)
  rw [← smoothCochainPullbackHom_id] at e
  exact congrArg (fun ψ => ψ.hom c) e

theorem bijective_smoothCohomologyPullback_diffeomorph (φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    Function.Bijective (smoothCohomologyPullback φ.symm φ.symm.contMDiff k) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨smoothCohomologyPullback φ φ.contMDiff k, fun c => ?_, fun c => ?_⟩
  · exact (smoothCohomologyPullback_comp_apply φ φ.contMDiff φ.symm φ.symm.contMDiff k c).symm.trans
      (smoothCohomologyPullback_eq_self_of_eq_id _ (fun x => φ.symm_apply_apply x) k c)
  · exact (smoothCohomologyPullback_comp_apply φ.symm φ.symm.contMDiff φ φ.contMDiff k c).symm.trans
      (smoothCohomologyPullback_eq_self_of_eq_id _ (fun x => φ.apply_symm_apply x) k c)

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- **(i)** Being de Rham is invariant under diffeomorphisms. -/
theorem IsDeRhamIso.of_diffeomorph (φ : M ≃ₘ⟮I, J⟯ N) (h : IsDeRhamIso I M) :
    IsDeRhamIso J N := by
  intro k
  have hA : Function.Bijective
      (pullbackCohomologyMap φ.symm φ.symm.contMDiff k).hom :=
    (deRhamCohomologyEquivOfDiffeomorph φ k).bijective
  have hcomm : (deRhamHom (I := J) (M := N) k) ∘
      (pullbackCohomologyMap φ.symm φ.symm.contMDiff k).hom =
      (smoothCohomologyPullback φ.symm φ.symm.contMDiff k) ∘ (deRhamHom (I := I) (M := M) k) :=
    funext (deRhamHom_naturality φ.symm φ.symm.contMDiff k)
  rw [← Function.Bijective.of_comp_iff _ hA, hcomm]
  exact (bijective_smoothCohomologyPullback_diffeomorph φ k).comp (h k)

theorem isDeRhamIso_diffeomorph_iff (φ : M ≃ₘ⟮I, J⟯ N) : IsDeRhamIso I M ↔ IsDeRhamIso J N :=
  ⟨fun h => h.of_diffeomorph φ, fun h => h.of_diffeomorph φ.symm⟩

end Diffeo

/-! ### (ii) Open subsets of a finite-dimensional normed space -/

section NormedSpace

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex open sets are de Rham (star-shaped base case (H1), and the empty set). -/
theorem isDeRhamIso_of_convex (U : Opens E) (hU : Convex ℝ (U : Set E)) :
    IsDeRhamIso 𝓘(ℝ, E) U := by
  rcases (U : Set E).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · have : IsEmpty U := ⟨fun p => (Set.eq_empty_iff_forall_notMem.mp h) p.1 p.2⟩
    exact isDeRhamIso_of_isEmpty 𝓘(ℝ, E)
  · exact fun k => deRhamHom_bijective_of_starConvex U (hU.starConvex hc) hc k

/-- **(ii)** Every open subset of a finite-dimensional real normed space is de Rham, given the
Mayer–Vietoris step (H2) and the disjoint-union step (H3) for open subsets of `E`. -/
theorem isDeRhamIso_opens_normedSpace [FiniteDimensional ℝ E]
    (hMV : MayerVietorisStep 𝓘(ℝ, E) E) (hDU : DisjointUnionStep 𝓘(ℝ, E) E) (W : Opens E) :
    IsDeRhamIso 𝓘(ℝ, E) W :=
  bredon_induction (fun U => IsDeRhamIso 𝓘(ℝ, E) U) isDeRhamIso_of_convex hMV hDU W

end NormedSpace

/-! ### (iii) Open subsets of a chart domain -/

section Charts

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The image of an open subset `U` of `M` under the extended chart at `x`, as an open subset
of `E` (for `U` inside the chart domain, this is `extChartAt I x '' U`). -/
def chartImage (x : M) (U : Opens M) : Opens E :=
  ⟨(extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (U : Set M),
    (continuousOn_extChartAt_symm (I := I) x).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) x) U.isOpen⟩

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem mem_extChartAt_source_of_subset {x : M} {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x).source) (p : U) :
    (p : M) ∈ (extChartAt I x).source := by
  rw [extChartAt_source]
  exact hU p.2

/-- The extended chart restricted to an open subset of its domain, as an equivalence onto its
image. -/
def chartEquiv (x : M) (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H x).source) :
    U ≃ chartImage I x U where
  toFun p := ⟨extChartAt I x p, (extChartAt I x).map_source
      (mem_extChartAt_source_of_subset I hU p), by
    change (extChartAt I x).symm (extChartAt I x p) ∈ U
    rw [(extChartAt I x).left_inv (mem_extChartAt_source_of_subset I hU p)]
    exact p.2⟩
  invFun q := ⟨(extChartAt I x).symm q, q.2.2⟩
  left_inv p := Subtype.ext ((extChartAt I x).left_inv (mem_extChartAt_source_of_subset I hU p))
  right_inv q := Subtype.ext ((extChartAt I x).right_inv q.2.1)

/-- **A chart restricted to an open subset of its domain is a diffeomorphism onto its image.** -/
def chartDiffeomorph (x : M) (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H x).source) :
    U ≃ₘ⟮I, 𝓘(ℝ, E)⟯ chartImage I x U where
  toEquiv := chartEquiv I x U hU
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (chartImage I x U) _).mp ?_
    intro p
    exact (contMDiffAt_subtype_iff (f := extChartAt I x)).mpr
      ((contMDiffOn_extChartAt (x := x)).contMDiffAt
        ((chartAt H x).open_source.mem_nhds (hU p.2)))
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff U _).mp ?_
    intro q
    exact (contMDiffAt_subtype_iff (f := (extChartAt I x).symm)).mpr
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target (I := I) x).mem_nhds q.2.1))

/-- **(iii)** If all open subsets of `E` are de Rham, so is every open subset of `M` contained in
a chart domain. -/
theorem isDeRhamIso_of_subset_chartAt (hE : ∀ W : Opens E, IsDeRhamIso 𝓘(ℝ, E) W) (x : M)
    (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H x).source) : IsDeRhamIso I U :=
  (hE (chartImage I x U)).of_diffeomorph (chartDiffeomorph I x U hU).symm

/-! ### (iv) Finite unions of chart-contained open sets; compact manifolds -/

/-- **(iv)** A finite union of open sets each contained in a chart domain is de Rham, given (iii)
and the Mayer–Vietoris step (H2) on `M`. -/
theorem isDeRhamIso_biSup_of_subset_chartAt
    (hchart : ∀ (x : M) (U : Opens M), (U : Set M) ⊆ (chartAt H x).source → IsDeRhamIso I U)
    (hMV : MayerVietorisStep I M) {α : Type*} (s : Finset α) :
    ∀ W : α → Opens M, (∀ a ∈ s, ∃ x, (W a : Set M) ⊆ (chartAt H x).source) →
      IsDeRhamIso I (⨆ a ∈ s, W a : Opens M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W _
    have : IsEmpty (⨆ a ∈ (∅ : Finset α), W a : Opens M) := ⟨fun p => by
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp p.2
      obtain ⟨h, _⟩ := Opens.mem_iSup.mp ha
      exact Finset.notMem_empty a h⟩
    exact isDeRhamIso_of_isEmpty I
  | @insert a s ha ih =>
    intro W hW
    obtain ⟨x, hx⟩ := hW a (Finset.mem_insert_self a s)
    refine IsDeRhamIso.of_opens_eq (Finset.iSup_insert a s W).symm ?_
    refine hMV _ _ (hchart x _ hx) (ih W fun b hb => hW b (Finset.mem_insert_of_mem hb)) ?_
    exact (ih (fun b => W a ⊓ W b) fun b _ => ⟨x, fun y hy => hx hy.1⟩).of_opens_eq
      (inf_iSup₂_eq (f := fun b (_ : b ∈ s) => W b) (W a)).symm

/-- The open submanifold `⊤` of `M` is diffeomorphic to `M`. -/
def topDiffeomorph : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M where
  toFun := Subtype.val
  invFun x := ⟨x, Opens.mem_top x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) _).mp contMDiff_id

/-- **(iv)** A compact manifold is de Rham, given (iii) and the Mayer–Vietoris step (H2) on `M`. -/
theorem isDeRhamIso_of_compactSpace [CompactSpace M]
    (hchart : ∀ (x : M) (U : Opens M), (U : Set M) ⊆ (chartAt H x).source → IsDeRhamIso I U)
    (hMV : MayerVietorisStep I M) : IsDeRhamIso I M := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (chartAt H x).source)
    (fun x : M => chart_source_mem_nhds H x)
  let W : M → Opens M := fun x => ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  have hcov : (⨆ x ∈ t, W x : Opens M) = ⊤ := by
    apply Opens.ext
    simpa [W, Opens.coe_iSup] using ht
  have h := isDeRhamIso_biSup_of_subset_chartAt I hchart hMV t W (fun x _ => ⟨x, subset_rfl⟩)
  exact (h.of_opens_eq hcov).of_diffeomorph (topDiffeomorph I)

/-- **De Rham theorem for a compact manifold, conditional form.** For a compact boundaryless
manifold `M` modelled on a finite-dimensional real normed space `E`, the de Rham homomorphism
`H^k_dR(M) → H^k_smooth(M; ℝ)` is bijective in every degree, given the Mayer–Vietoris step (H2)
for open subsets of `E` and of `M` and the countable disjoint-union step (H3) for open subsets
of `E`. (The star-shaped base case (H1) and Bredon's induction principle (H4) are proved.) -/
theorem deRhamTheorem_of_compactSpace [FiniteDimensional ℝ E] [CompactSpace M]
    (hMVE : MayerVietorisStep 𝓘(ℝ, E) E) (hDUE : DisjointUnionStep 𝓘(ℝ, E) E)
    (hMVM : MayerVietorisStep I M) : IsDeRhamIso I M :=
  isDeRhamIso_of_compactSpace I
    (fun x U hU => isDeRhamIso_of_subset_chartAt I (isDeRhamIso_opens_normedSpace hMVE hDUE) x U hU)
    hMVM

end Charts

end IndexTheory.DeRham
