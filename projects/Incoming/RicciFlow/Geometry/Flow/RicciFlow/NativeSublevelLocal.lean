/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelDensity

/-! # Locality of Dirichlet graph approximation -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Only a neighborhood of each point of the boundary needs graph smoothing. -/
def nativeSublevelLocalDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) : Prop :=
  ∀ x : M, ρ x = l → ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∀ f : M → ℝ, nativeSublevelTrace g ρ l f → tsupport f ⊆ U →
      nativeSublevelDensity g ρ l f

/-- The local criterion for density in the physical graph norm. -/
def nativeSublevelLocalContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l → nativeSublevelLocalDensity g ρ l →
    ∀ f : M → ℝ, nativeSublevelTrace g ρ l f → nativeSublevelDensity g ρ l f

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
open private graph_measurable transfer_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelDensity
open private in_open_sublevel from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelGraph

omit [SigmaCompactSpace M] [T2Space M] in
private lemma graph_sub (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f h : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f x)
    (hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ h x) :
    nativeGraphSquare g (fun y => f y - h y) x ≤
      2 * (nativeGraphSquare g f x + nativeGraphSquare g h x) := by
  have hg : gradFun g (fun y => f y - h y) x = gradFun g f x - gradFun g h x :=
    gradientFun_sub g (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))
  have h₁ (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith only [sq_nonneg (a + b)]
  have h₂ (a b : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x (a - b) (a - b) ≤ 2 * (g.inner x a a + g.inner x b b) := by
    have hp := metric_inner_self_nonneg g x (a + b)
    simp only [map_add, add_apply, map_sub, sub_apply] at hp ⊢
    linarith only [hp]
  unfold nativeGraphSquare
  rw [laplacian_sub_at_of_contMDiffAt _ _ hf hh]
  simp only [normGradSqFun_def, hg]
  linarith only [h₁ (f x) (h x), h₂ (gradFun g f x) (gradFun g h x),
    h₁ (laplacian (LeviCivita g) g f x) (laplacian (LeviCivita g) g h x)]

private lemma density_sub (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hr : RegularLevel (E := E) ρ l)
    (f h : M → ℝ) (hf : nativeSublevelTrace g ρ l f) (hh : nativeSublevelTrace g ρ l h)
    (df : nativeSublevelDensity g ρ l f) (dh : nativeSublevelDensity g ρ l h) :
    nativeSublevelDensity g ρ l (fun x => f x - h x) := by
  unfold nativeSublevelDensity
  intro μ ε hε
  obtain ⟨a, ha, hi, he⟩ := df (ε / 4) (by positivity)
  obtain ⟨b, hb, hj, hk⟩ := dh (ε / 4) (by positivity)
  let v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x => a x - b x, a.contMDiff.sub b.contMDiff⟩
  refine ⟨v, fun x hx => ?_, ?_⟩
  · change a x - b x = 0
    rw [ha x hx, hb x hx, sub_self]
  let F := fun x => a x - f x
  let H := fun x => b x - h x
  have hs : (fun x => v x - (f x - h x)) = fun x => F x - H x := by
    funext x
    change a x - b x - (f x - h x) = a x - f x - (b x - h x)
    ring
  rw [hs]
  have hs₁ (x : M) (hx : ρ x < l) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F x :=
    (a.contMDiff x).sub (hf.1 x hx)
  have hs₂ (x : M) (hx : ρ x < l) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ H x :=
    (b.contMDiff x).sub (hh.1 x hx)
  have hm := (graph_measurable g ρ l hr (fun x => F x - H x)
    (fun x hx => (hs₁ x hx).sub (hs₂ x hx))).2
  have ht := transfer_bound (hi.add hj) hm (fun x => add_nonneg
    (add_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _)) (sq_nonneg _))
    ((in_open_sublevel g ρ l hr).mono fun x hx => graph_sub g (hs₁ x hx) (hs₂ x hx))
  refine ⟨ht.1, ht.2.trans ?_⟩
  simp only [Pi.add_apply, integral_add hi hj]
  linarith only [he, hk]

private def good_patch (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (U : Set M) : Prop :=
  ∀ f : M → ℝ, nativeSublevelTrace g ρ l f → tsupport f ⊆ U → nativeSublevelDensity g ρ l f

private lemma away (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) :
    good_patch g ρ l {x | ρ x < l} := by
  intro f hf hs
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f :=
    contMDiff_of_tsupport fun x hx => hf.1 x (hs hx)
  unfold nativeSublevelDensity
  intro μ ε hε
  refine ⟨⟨f, h⟩, fun x hx => hf.2.1 x (not_lt.mpr hx.ge), ?_⟩
  have he : nativeGraphSquare g (fun x => f x - f x) = fun _ => 0 := by
    funext x
    simp only [nativeGraphSquare, sub_self, normGradSqFun_def,
      Geometry.Operator.gradFun_const, laplacian_const]
    simp
  change Integrable (nativeGraphSquare g (fun x => f x - f x)) μ ∧
    (∫ x, nativeGraphSquare g (fun y => f y - f y) x ∂μ) ≤ ε
  rw [he, integral_zero]
  exact ⟨integrable_zero _ _ _, hε.le⟩

private lemma patch_union (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hc : IsCompact (domain ρ l))
    (hr : RegularLevel (E := E) ρ l) {U V : Set M} (hu : IsOpen U) (hv : IsOpen V)
    (h₁ : good_patch g ρ l U) (h₂ : good_patch g ρ l V) : good_patch g ρ l (U ∪ V) := by
  intro f hf hs
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let A := tsupport f ∩ Uᶜ
  let B := tsupport f ∩ Vᶜ
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x ha hb => ?_
    exact (hs ha.1).elim ha.2 hb.2
  obtain ⟨χ, hz, ho, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E)
    ((isClosed_tsupport f).inter hu.isClosed_compl) ((isClosed_tsupport f).inter hv.isClosed_compl)
    hd (n := ⊤)
  let ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨fun x => χ x - 1, χ.contMDiff.sub contMDiff_const⟩
  let a := fun x => χ x * f x
  let b := fun x => ψ x * f x
  have ha : tsupport a ⊆ U := by
    intro x hx
    by_contra hn
    have ht : x ∈ A := ⟨tsupport_mul_subset_right hx, hn⟩
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hz.filter_mono (nhds_le_nhdsSet ht)] with y hy
    simp [a, hy]
  have hb : tsupport b ⊆ V := by
    intro x hx
    by_contra hn
    have ht : x ∈ B := ⟨tsupport_mul_subset_right hx, hn⟩
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [ho.filter_mono (nhds_le_nhdsSet ht)] with y hy
    simp [b, ψ, hy]
  have hm := (native_sublevel_density g ρ l hc hr f hf).1
  have he : (fun x => a x - b x) = f := by
    funext x
    change χ x * f x - (χ x - 1) * f x = f x
    ring
  rw [← he]
  exact density_sub g ρ l hr a b (hm χ) (hm ψ) (h₁ a (hm χ) ha) (h₂ b (hm ψ) hb)

/-- Use compact induction on the actual sublevel. The cutoffs and tolerances
are all chosen at a single fixed metric. -/
theorem native_sublevel_local (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelLocalContract g := by
  intro ρ l hc hr hloc f hf
  let P := fun s : Set M => ∃ U : Set M, IsOpen U ∧ s ⊆ U ∧ good_patch g ρ l U
  have hw : IsOpen {x | ρ x < l} := isOpen_lt ρ.contMDiff.continuous continuous_const
  have h : P (domain ρ l) := by
    refine hc.induction_on (p := P) ⟨_, hw, empty_subset _, away g ρ l⟩ ?_ ?_ ?_
    · rintro s t hst ⟨U, hu, ht, hg⟩
      exact ⟨U, hu, hst.trans ht, hg⟩
    · rintro s t ⟨U, hu, hs, h₁⟩ ⟨V, hv, ht, h₂⟩
      exact ⟨U ∪ V, hu.union hv, union_subset_union hs ht, patch_union g ρ l hc hr hu hv h₁ h₂⟩
    intro x hx
    rcases lt_or_eq_of_le (show ρ x ≤ l from hx) with hlt | heq
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hlt), _, hw, Subset.rfl, away g ρ l⟩
    obtain ⟨U, hu, hxU, hg⟩ := hloc x heq
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxU), U, hu, Subset.rfl, hg⟩
  obtain ⟨U, _, hs, hg⟩ := h
  apply hg f hf
  refine Subset.trans (closure_minimal ?_ hc.isClosed) hs
  intro x hx
  exact le_of_lt (show ρ x < l from Classical.byContradiction fun he => hx (hf.2.1 x he))

end DifferentialGeometry.PDE.RicciFlow
end
