/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasConstruction
import RicciFlow.VolumeDichotomy.SignedAxialGlobalAtlas

/-! # Global invariant axial data produced from an intrinsic simple-top region -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The global data are actual local principal-line data, rather than
arbitrary scalar/vector witnesses satisfying an integral estimate. -/
def ExteriorAxialPrincipalDataAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (X : SmoothTangentField (I := I) (M := M))
    (r : M → ℝ) (x : M) : Prop :=
  ∃ ν n : SmoothTangentField (I := I) (M := M), ∀ᶠ y in 𝓝 x,
    let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    ν y = potentialUnitNormal g f y ∧ X y = axialYanoFlux g n y ∧
    r y = ricciTensor g y (n y) (n y) ∧
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I y),
      (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
      e 0 = ν y ∧ e 1 = n y ∧
      pointwiseHorizontalHodgeMatrix g y (fun i => e i.succ) = Matrix.diagonal μ ∧
      μ 1 ≤ μ 2 ∧ μ 2 < μ 0

/-- Actual simple-top spectrum on an open neighborhood constructs a common
smooth lower trace and invariant axial flux/Ricci data near a compact support.
No normal field, eigenfield, chart, principal basis, or gluing law is supplied. -/
theorem exists_exterior_axial_data_near_compact [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hp : ∀ x ∈ Ω, 0 < normGradSqFun g f x)
    (hgap : ∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ∃ (b : C^∞⟮I, M; ℝ⟯) (X : SmoothTangentField (I := I) (M := M))
      (r : C^∞⟮I, M; ℝ⟯),
      ((b : M → ℝ) =ᶠ[𝓝ˢ K] fun x =>
        signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1 +
          signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2) ∧
      ∀ x ∈ K, ExteriorAxialPrincipalDataAt g f X r x := by
  obtain ⟨b, hb⟩ := exists_exterior_lower_trace_representative g f hdim hK hΩ hKΩ hp hgap
  obtain ⟨W, hW, hKW, hbW⟩ := eventually_nhdsSet_iff_exists.mp hb
  let V := Ω ∩ W
  have hV : IsOpen V := hΩ.inter hW
  have hKV : K ⊆ V := fun x hx => ⟨hKΩ hx, hKW hx⟩
  obtain ⟨A⟩ := exists_exterior_simple_top_atlas g f hdim hV
    (fun x hx => hp x hx.1) (fun x hx => hgap x hx.1)
  have hcover : ∀ x ∈ V, ∃ i : V, x ∈ A.patch i := by
    intro x hx
    exact ⟨⟨x, hx⟩, A.center_mem ⟨x, hx⟩⟩
  have hunit : ∀ i x, x ∈ A.patch i → g.inner x (A.axis i x) (A.axis i x) = 1 := by
    intro i x hx
    obtain ⟨e, ho, h0, h1, _⟩ := A.principal i x hx
    rw [← h1, ho]
    simp
  have hcompat : ∀ i j x, x ∈ A.patch i → x ∈ A.patch j →
      bianchiLineTensor g (A.axis i) x = bianchiLineTensor g (A.axis j) x := by
    intro i j x hi hj
    obtain ⟨e, ho, h0, h1, hd, hl, hg⟩ := A.principal i x hi
    obtain ⟨e', ho', h0', h1', hd', hl', hg'⟩ := A.principal j x hj
    have hn := h0.trans (A.normal_eq i x hi)
    have hn' := h0'.trans (A.normal_eq j x hj)
    have hs := signed_top_vectors_eq_or_neg g x (potentialUnitNormal g f x)
      e e' _ _ hn hn' ho ho' hd hd' hl hg hl' hg'.le
    rw [h1, h1'] at hs
    exact (bianchiLineTensor_eq_of_pointwise_sign g (A.axis j) (A.axis i) x hs).symm
  obtain ⟨X, r, hr⟩ := exists_axial_global_data_near_compact g hK hV hKV
    A.patch A.isOpen_patch hcover A.axis hcompat hunit
  refine ⟨b, X, r, hb, ?_⟩
  intro x hx
  let i : V := ⟨x, hKV hx⟩
  have hi : x ∈ A.patch i := A.center_mem i
  refine ⟨A.normal i, A.axis i, ?_⟩
  filter_upwards [(hr i x hx hi).1, (hr i x hx hi).2,
    (A.isOpen_patch i).mem_nhds hi] with y hyX hyr hy
  exact ⟨A.normal_eq i y hy, hyX, hyr, A.principal i y hy⟩

end RicciFlow.VolumeDichotomy
