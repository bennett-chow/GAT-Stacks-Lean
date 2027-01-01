/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedSpectrumDistance

/-! # Spatial regularity of the intrinsic ordered horizontal spectrum -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace Mat Mat := chartedSpaceSelf _
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A single smooth horizontal gauge represents all ordered spectra on a neighborhood
of a regular potential level. The orthogonal diagonalizations need only exist pointwise. -/
theorem exists_signedPrincipalSpectrum_gauge (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) {x : M}
    (hp : 0 < normGradSqFun g f x) :
    ∃ A : M → Mat, ContMDiffAt I 𝓘(ℝ,Mat) 1 A x ∧ ∀ᶠ y in 𝓝 x,
      let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
      ∃ Q : Mat, Q * Qᵀ = 1 ∧ Q * A y * Qᵀ = Matrix.diagonal μ ∧ μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 := by
  obtain ⟨b,hb,ho,_⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
    (potentialUnitNormal_unit g f x hp)
  obtain ⟨G⟩ := exists_potentialSynchronousFrameAt g f x hp (fun i => b i.succ)
    (fun i => by rw [← hb,ho]; exact ite_eq_right (Fin.succ_ne_zero i))
    (fun i j => by simpa only [Fin.succ_inj] using ho i.succ j.succ)
  refine ⟨horizontalHodgeSectionalMatrix g G.horizontal,
    (horizontalHodgeSectionalMatrix_contMDiffAt g G.horizontal x).of_le (by simp),?_⟩
  filter_upwards [G.orthonormal_germ,G.normal_germ] with y hON hy
  intro μ
  let F : Fin 4 → TangentSpace I y := Fin.cons (G.normal y) (fun j => G.horizontal j y)
  have hF (i j : Fin 4) : g.inner y (F i) (F j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
    · simpa [F] using hON.1
    · simpa [F, g.symm y (G.normal y) (G.horizontal q y), Ne.symm (Fin.succ_ne_zero q)]
        using hON.2.1 q
    · simpa [F, Fin.succ_ne_zero p] using hON.2.1 p
    · simpa [F] using hON.2.2 p q
  obtain ⟨B,hB⟩ := basis_of_orthonormal_four_frame g y hdim F hF
  have hBo (i j : Fin 4) : g.inner y (B i) (B j) = if i = j then 1 else 0 := by
    rw [hB,hB,hF]
  have hn : B 0 = potentialUnitNormal g f y := (hB 0).trans hy
  obtain ⟨c,hc,hco,hcd,h₁,h₂⟩ := exists_frame_for_signedPrincipalSpectrum g hdim y
    (potentialUnitNormal g f y)
    (by rw [← hn,hBo]; simp)
  obtain ⟨Q,_,hQ,he⟩ := exists_horizontal_hodge_frame_change g y B c hBo hco (hn.trans hc.symm)
  have hh : pointwiseHorizontalHodgeMatrix g y (fun j => B j.succ) =
      horizontalHodgeSectionalMatrix g G.horizontal y := by
    ext i j
    simp only [pointwiseHorizontalHodgeMatrix,horizontalHodgeSectionalMatrix,hB,F,Fin.cons_succ]
  rw [hh] at he
  exact ⟨Q,hQ,he.symm.trans hcd,h₁,h₂⟩

/-- At a regular potential level, one metric Lipschitz bound controls the three genuine
ordered curvature values. This includes a collision of the two largest eigenvalues. -/
theorem signedPrincipalSpectrum_riemannian_lipschitz_at (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) {x : M}
    (hp : 0 < normGradSqFun g f x) :
    ∃ (K : ℝ≥0) (U : Set M), U ∈ 𝓝 x ∧ ∀ y ∈ U, ∀ z ∈ U, ∀ k : Fin 3,
      edist (signedPrincipalSpectrum g y (potentialUnitNormal g f y) k)
        (signedPrincipalSpectrum g z (potentialUnitNormal g f z) k) ≤
          (K : ℝ≥0∞) * riemannianEDistOf g y z := by
  obtain ⟨A,hA,ha⟩ := exists_signedPrincipalSpectrum_gauge g f hdim hp
  obtain ⟨L,V,hV,hL⟩ := exists_local_riemannian_lipschitz_to_model g hA
  let U := V ∩ {y | let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
                     ∃ Q : Mat, Q * Qᵀ = 1 ∧ Q * A y * Qᵀ = Matrix.diagonal μ ∧
                       μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0}
  refine ⟨21*L,U,inter_mem hV ha,?_⟩
  intro y hy z hz k
  obtain ⟨Q,hQ,hD,hl,hr⟩ := hy.2
  obtain ⟨P,hP,hB,h₁,h₂⟩ := hz.2
  have hb := ordered_horizontal_spectrum_dist (A y) (A z) Q P _ _ hQ hP hD hB hl hr h₁ h₂ k
  have he := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_mul (by norm_num),← edist_dist,← edist_dist] at he
  calc
    _ ≤ ENNReal.ofReal 21 * edist (A y) (A z) := he
    _ ≤ ENNReal.ofReal 21 * (L * riemannianEDistOf g y z) := mul_right_mono (hL y hy.1 z hz.1)
    _ = _ := by norm_num [ENNReal.coe_mul,mul_assoc]

/-- The intrinsic ordered values are continuous at every regular point of the potential. -/
theorem signedPrincipalSpectrum_continuousAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) {x : M}
    (hp : 0 < normGradSqFun g f x) (k : Fin 3) :
    ContinuousAt (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) k) x := by
  obtain ⟨A,hA,ha⟩ := exists_signedPrincipalSpectrum_gauge g f hdim hp
  obtain ⟨P,hP,hB,h₁,h₂⟩ := ha.self_of_nhds
  apply Metric.tendsto_nhds.mpr
  intro r hr
  have hd := Metric.tendsto_nhds.mp hA.continuousAt (r/21) (by positivity)
  filter_upwards [ha,hd] with y hy hdist
  obtain ⟨Q,hQ,hD,hl,hu⟩ := hy
  have h := ordered_horizontal_spectrum_dist (A y) (A x) Q P _ _ hQ hP hD hB hl hu h₁ h₂ k
  linarith only [h,hdist]

end RicciFlow.VolumeDichotomy
