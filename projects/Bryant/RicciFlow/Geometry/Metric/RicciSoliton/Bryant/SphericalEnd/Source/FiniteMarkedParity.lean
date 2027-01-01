/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedPhysicalEvent

/-! # One-sheeted rectangle testing on the union of disjoint parameterized cores -/
noncomputable section
open Set Filter MeasureTheory Manifold Function
open scoped ContDiff Manifold Topology ENNReal
namespace BryantBlueprint.SphericalEnd

/-- Disjoint injectively-coordinate-marked pieces admit a single physical inverse
on their union, including its exact image in the physical manifold. -/
theorem exists_core_lift {κ V M : Type*} [Nonempty M] {X : κ → Type*}
    (C : ∀ a, Set (X a)) (χ : ∀ a, X a → V) (σ : ∀ a, X a → M)
    (hinj : ∀ a, InjOn (χ a) (C a)) (hsep : Pairwise (Disjoint on fun a => χ a '' C a)) :
    ∃ lift : V → M, (∀ a, ∀ x ∈ C a, lift (χ a x) = σ a x) ∧
      lift '' (⋃ a, χ a '' C a) = ⋃ a, σ a '' C a := by
  classical
  let K := ⋃ a, χ a '' C a
  have hex : ∀ y ∈ K, ∃ a, ∃ x ∈ C a, χ a x = y := fun _ h => mem_iUnion.mp h
  let T := (a : κ) × C a
  let c (v : T) : V := χ v.1 v.2.val
  let v (r : T) : M := σ r.1 r.2.val
  have hc : Injective c := by
    rintro ⟨a, x⟩ ⟨b, y⟩ he
    change χ a x = χ b y at he
    have hab : a = b := by
      by_contra hne
      exact Set.disjoint_left.mp (hsep hne) (mem_image_of_mem _ x.2)
        (he.symm ▸ mem_image_of_mem _ y.2)
    subst b
    have hxy : x = y := Subtype.ext (hinj a x.2 y.2 he)
    cases hxy
    rfl
  let lift := Function.extend c v (fun _ => Classical.choice ‹Nonempty M›)
  have hmark (a : κ) (x : X a) (hx : x ∈ C a) : lift (χ a x) = σ a x :=
    hc.extend_apply v _ ⟨a, ⟨x, hx⟩⟩
  refine ⟨lift, hmark, ?_⟩
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, x, hx, rfl⟩ := hex u hu
    exact mem_iUnion.mpr ⟨a, x, hx, (hmark a x hx).symm⟩
  · intro hy
    obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact ⟨χ a x, mem_iUnion.mpr ⟨a, mem_image_of_mem _ hx⟩, hmark a x hx⟩

/-- The mass estimate for a correlated family of rectangle queries using all
selected physical chart pieces. The missing left endpoints, exceptional side,
and exceptional top appear in their own sampling measures. -/
theorem measure_event_le_of_parameterized_physical_cores
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (Z : M → EuclideanSpace ℝ (Fin 3)) (w h : M → ℝ)
    (hZ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z)
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hh : Continuous h)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (ν τ θ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure θ] (hμ : μ ≪ volume) (hν : ν ≪ volume)
    {Q : Set (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ × ℝ)} (hQ : MeasurableSet Q)
    {κ : Type*} {X : κ → Type*} (L : ∀ a, Set (X a))
    (χ : ∀ a, X a → EuclideanSpace ℝ (Fin 3) × ℝ) (σ : ∀ a, X a → M)
    (hinj : ∀ a, InjOn (χ a) (L a)) (hsep : Pairwise (Disjoint on fun a => χ a '' L a))
    (hcoord : ∀ a, ∀ x ∈ L a, (Z (σ a x), w (σ a x)) = χ a x)
    {B C D : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    {b : ℝ} (hbad : ∀ x ∉ ⋃ a, σ a '' L a, h x ≤ b → (Z x, w x) ∈ C ∧ (Z x, h x) ∈ D)
    (hwin : ∀ q ∈ Q, q.2.1 < q.2.2.1 ∧ q.2.2.2 ≤ b ∧
      ((q.1, q.2.1) ∉ ⋃ a, χ a '' L a → (q.1, q.2.1) ∈ B))
    (htest : ∀ q ∈ Q, ∀ a, ∀ x ∈ L a, (χ a x).1 = q.1 →
      ((χ a x).2 = q.2.1 → h (σ a x) ≤ q.2.2.2) ∧
      ((χ a x).2 = q.2.2.1 → q.2.2.2 < h (σ a x)) ∧
      ((χ a x).2 ∈ Icc q.2.1 q.2.2.1 → h (σ a x) ≠ q.2.2.2)) :
    (μ.prod (ν.prod (τ.prod θ))) Q ≤ (μ.prod ν) (B ∪ C) + (μ.prod τ) C + (μ.prod θ) D := by
  obtain ⟨lift, hl, himg⟩ := exists_core_lift L χ σ hinj hsep
  apply measure_event_le_of_marked_physical_core I Z w h hZ hw hh μ ν τ θ hμ hν hQ lift
      (K := ⋃ a, χ a '' L a) (b := b) _ hB hC hD (by rwa [himg])
  · intro z l r a hq
    obtain ⟨h₁, h₂, h₃⟩ := hwin (z, l, r, a) hq
    refine ⟨h₁, h₂, h₃, ?_, ?_, ?_⟩
    · intro hm
      obtain ⟨j, x, hx, he⟩ := mem_iUnion.mp hm
      rw [← he, hl j x hx]
      exact (htest _ hq j x hx (congrArg Prod.fst he)).1 (congrArg Prod.snd he)
    · intro hm
      obtain ⟨j, x, hx, he⟩ := mem_iUnion.mp hm
      rw [← he, hl j x hx]
      exact (htest _ hq j x hx (congrArg Prod.fst he)).2.1 (congrArg Prod.snd he)
    · intro v hv hm
      obtain ⟨j, x, hx, he⟩ := mem_iUnion.mp hm
      rw [← he, hl j x hx]
      exact (htest _ hq j x hx (congrArg Prod.fst he)).2.2 ((congrArg Prod.snd he).symm ▸ hv)
  · intro y hy
    obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.mp hy
    rw [hl a x hx, hcoord a x hx]

end BryantBlueprint.SphericalEnd
