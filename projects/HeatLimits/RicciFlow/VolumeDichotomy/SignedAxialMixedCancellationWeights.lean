/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationScalar
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasConstruction

/-! # One agreed smooth signed-ray weight and Bianchi test coefficient near compact support -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
/-- The two actual scalar coefficients admit common global smooth
representatives near the whole compact support. They are not chosen separately
on each oriented eigenline patch. -/
theorem exists_axial_mixed_weights_near_compact (w b : C^∞⟮I, M; ℝ⟯)
    (k : ℝ) {K : Set M} (hK : IsCompact K)
    (hw : ∀ x ∈ K, 0 < w x) (hden : ∀ x ∈ K, 0 < w x - b x / 2) :
    ∃ om ζ : C^∞⟮I, M; ℝ⟯,
      ((om : M → ℝ) =ᶠ[𝓝ˢ K] fun x => 4*(w x)^2-k*b x/w x) ∧
      ((ζ : M → ℝ) =ᶠ[𝓝ˢ K] fun x => 8*w x/(w x - b x / 2)) := by
  let U := {x | 0 < w x ∧ 0 < w x - b x / 2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const w.contMDiff.continuous).inter
      (isOpen_lt continuous_const (w.contMDiff.continuous.sub (b.contMDiff.continuous.div_const 2)))
  have hKU : K ⊆ U := fun x hx => ⟨hw x hx, hden x hx⟩
  have homega : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => 4 * (w y) ^ 2 - k * b y / w y) x := by
    intro x hx
    exact (contMDiff_const.mul (w.contMDiff.pow 2) x).sub
      (((contMDiff_const.mul b.contMDiff) x).div₀ (w.contMDiff x) hx.1.ne')
  have hzeta : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => 8 * w y / (w y - b y / 2)) x := by
    intro x hx
    exact ((contMDiff_const.mul w.contMDiff) x).div₀
      ((w.contMDiff.sub (b.contMDiff.div_const 2)) x) hx.2.ne'
  obtain ⟨om, hω⟩ := exists_smooth_scalar_representative_near_compact hK hU hKU _ homega
  obtain ⟨ζ, hζ⟩ := exists_smooth_scalar_representative_near_compact hK hU hKU _ hzeta
  exact ⟨om, ζ, hω, hζ⟩

/-- The actual intrinsic top value has an agreed global smooth
representative near compact simple-top support, even at lower ties. -/
theorem exists_axial_mixed_top_representative (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hp : ∀ x ∈ Ω, 0 < normGradSqFun g f x)
    (hgap : ∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ∃ w : C^∞⟮I, M; ℝ⟯, (w : M → ℝ) =ᶠ[𝓝ˢ K]
      fun x => signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0 := by
  apply exists_smooth_scalar_representative_near_compact hK hΩ hKΩ
  intro x hx
  exact exterior_intrinsic_top_contMDiffAt g f hdim x (hp x hx) (hgap x hx)

/-- On positive simple-top support, the agreed top representative can be
chosen globally positive. Thus all rational signed-core test functions have
true globally smooth representatives, without changing any local derivative. -/
theorem exists_positive_axial_mixed_top_representative (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hp : ∀ x ∈ Ω, 0 < normGradSqFun g f x)
    (hgap : ∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0)
    (hpos : ∀ x ∈ K, 0 < signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ∃ w : C^∞⟮I, M; ℝ⟯, (∀ x, 0 < w x) ∧
      (w : M → ℝ) =ᶠ[𝓝ˢ K]
        fun x => signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0 := by
  obtain ⟨v, hv⟩ := exists_axial_mixed_top_representative g f hdim hK hΩ hKΩ hp hgap
  let V := {x | 0 < v x}
  have hV : IsOpen V := isOpen_lt continuous_const v.contMDiff.continuous
  have hKV : K ⊆ V := by
    intro x hx
    change 0 < v x
    rw [hv.self_of_nhdsSet hx]
    exact hpos x hx
  have hlog : ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => Real.log (v y)) x := by
    intro x hx
    exact (Real.contDiffAt_log.mpr (ne_of_gt hx)).contMDiffAt.comp x (v.contMDiff x)
  obtain ⟨L, hL⟩ := exists_smooth_scalar_representative_near_compact hK hV hKV _ hlog
  let w : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => Real.exp (L y), Real.contDiff_exp.contMDiff.comp L.contMDiff⟩
  refine ⟨w, fun y => Real.exp_pos (L y), ?_⟩
  filter_upwards [hL, hv, hV.mem_nhdsSet.mpr hKV] with y hyL hyv hyV
  change Real.exp (L y) = _
  rw [hyL, Real.exp_log hyV, hyv]

end RicciFlow.VolumeDichotomy
