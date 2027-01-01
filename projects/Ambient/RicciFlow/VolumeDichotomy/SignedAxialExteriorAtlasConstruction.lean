/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasGerm
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasScalar

/-! # The exterior simple-top atlas is constructed from the intrinsic spectrum -/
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

/-- A produced atlas of local actual unit top fields. The index is the region
itself; local principal frames are only pointwise witnesses and may cross at
lower ties. There is no globally oriented axis. -/
structure ExteriorSimpleTopAtlas (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (Ω : Set M) where
  normal : Ω → SmoothTangentField (I := I) (M := M)
  axis : Ω → SmoothTangentField (I := I) (M := M)
  patch : Ω → Set M
  isOpen_patch : ∀ p, IsOpen (patch p)
  center_mem : ∀ p, p.val ∈ patch p
  patch_subset : ∀ p, patch p ⊆ Ω
  normal_eq : ∀ p y, y ∈ patch p → normal p y = potentialUnitNormal g f y
  principal : ∀ p y, y ∈ patch p →
    let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I y),
      (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
      e 0 = normal p y ∧ e 1 = axis p y ∧
      pointwiseHorizontalHodgeMatrix g y (fun i => e i.succ) = Matrix.diagonal μ ∧
      μ 1 ≤ μ 2 ∧ μ 2 < μ 0

/-- Actual regularity and a strict top gap produce all smooth field and
principal-frame data required by compact signed-ray. Lower simplicity is absent. -/
theorem exists_exterior_simple_top_atlas (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    {Ω : Set M} (hΩ : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 0 < normGradSqFun g f x)
    (hgap : ∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    Nonempty (ExteriorSimpleTopAtlas g f Ω) := by
  classical
  have hlocal (p : Ω) : ∃ (ν n : SmoothTangentField (I := I) (M := M)) (U : Set M),
      IsOpen U ∧ p.val ∈ U ∧ U ⊆ Ω ∧
      (∀ y ∈ U, ν y = potentialUnitNormal g f y) ∧
      (∀ y ∈ U, let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I y),
          (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
          e 0 = ν y ∧ e 1 = n y ∧
          pointwiseHorizontalHodgeMatrix g y (fun i => e i.succ) = Matrix.diagonal μ ∧
          μ 1 ≤ μ 2 ∧ μ 2 < μ 0) := by
    obtain ⟨ν, n, w, b, he⟩ := exists_exterior_smooth_principal_germ g f hdim p.val
      (hp p.val p.property) (hgap p.val p.property)
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (he.and (hΩ.mem_nhds p.property))
    refine ⟨ν, n, U, hU, hpU, fun y hy => (hUsub hy).2, ?_, ?_⟩
    · intro y hy
      exact (hUsub hy).1.1
    · intro y hy
      exact (hUsub hy).1.2.2.2
  choose ν n U hU hcenter hsub hnormal hprincipal using hlocal
  exact ⟨⟨ν, n, U, hU, hcenter, hsub, hnormal, hprincipal⟩⟩

/-- The actual lower trace has one globally smooth representative agreeing
near the complete compact support, rather than independent patch choices. -/
theorem exists_exterior_lower_trace_representative [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hp : ∀ x ∈ Ω, 0 < normGradSqFun g f x)
    (hgap : ∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ∃ b : C^∞⟮I, M; ℝ⟯, (b : M → ℝ) =ᶠ[𝓝ˢ K]
      (fun x => signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1 +
        signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2) := by
  apply exists_smooth_scalar_representative_near_compact hK hΩ hKΩ
  intro x hx
  exact exterior_intrinsic_lower_trace_contMDiffAt g f hdim x (hp x hx) (hgap x hx)

end RicciFlow.VolumeDichotomy
