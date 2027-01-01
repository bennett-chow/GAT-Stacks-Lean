/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalFrameUniqueness
import RicciFlow.VolumeDichotomy.SignedOrderedFrame
import RicciFlow.VolumeDichotomy.SignedLowerBlockInvariant

/-! # Intrinsic scalar curvature weights on the potential-regular set -/

noncomputable section
open Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The ordered horizontal principal values in the manuscript slots (w,u,z).
At a non-unit normal, where there is no adapted orthonormal basis, the fallback is zero. -/
def signedPrincipalSpectrum (g : SmoothRiemannianMetric I M) (x : M) (n : TangentSpace I x) :
    Fin 3 → ℝ := by
  classical
  exact if h : ∃ (μ : Fin 3 → ℝ) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)),
      b 0 = n ∧ (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
      μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 then h.choose else 0

/-- Every potential-adapted ordered principal frame computes the same scalar function. -/
theorem signedPrincipalSpectrum_eq (g : SmoothRiemannianMetric I M) (x : M)
    (n : TangentSpace I x) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ)
    (hb : b 0 = n) (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ)
    (hu : μ 1 ≤ μ 2) (hz : μ 2 ≤ μ 0) : signedPrincipalSpectrum g x n = μ := by
  classical
  unfold signedPrincipalSpectrum
  split
  next h =>
    obtain ⟨c,hc,hC,hd,h₁,h₂⟩ := h.choose_spec
    exact signed_principal_frame_eigenvalues_eq g x n c b _ μ hc hb hC hON hd hdiag h₁ h₂ hu hz
  next h => exact False.elim (h ⟨μ,b,hb,hON,hdiag,hu,hz⟩)

/-- The intrinsic values are attained by an adapted frame, even at a repeated eigenvalue. -/
theorem exists_frame_for_signedPrincipalSpectrum (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) (n : TangentSpace I x) (hn : g.inner x n n = 1) :
    let μ := signedPrincipalSpectrum g x n
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I x), b 0 = n ∧
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
      μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 := by
  obtain ⟨b,μ,hb,hON,hd,hu,hz⟩ := exists_ordered_horizontal_principal_basis g hdim x n hn
  dsimp only
  rw [signedPrincipalSpectrum_eq g x n b μ hb hON hd hu hz]
  exact ⟨b,hb,hON,hd,hu,hz⟩

/-- The signed excess U-L as one scalar function of the ordered spectrum. The outside
value is zero. The exterior joining theorem supplies agreement on the overlap. -/
def signedJoinedExcess (μ : Fin 3 → ℝ) (a N A α ρ δ ε : ℝ) (J : ℝ → ℝ) : ℝ :=
  let w := μ 0
  let b := μ 1 + μ 2
  let c := Real.sqrt ((μ 2 - μ 1)^2 + ε^2)
  if b/w < 4*δ then a*J ((w-(N+2*w)*b+A*b^2/w+α*c)/a-(1-ρ)) else 0

/-- The invariant matrix regularization and the scalar gap used in the joined function
agree, including a double lower eigenvalue. -/
theorem regularizedLowerBlockGap_eq_ordered (μ : Fin 3 → ℝ) (hu : μ 1 ≤ μ 2)
    (hz : μ 2 < μ 0) (ε : ℝ) :
    regularizedLowerBlockGap ε (Matrix.diagonal μ) = Real.sqrt ((μ 2 - μ 1)^2 + ε^2) := by
  have he : ![μ 0,μ 1,μ 2] = μ := by funext i; fin_cases i <;> rfl
  have h := lowerBlockSquaredGap_diagonal_of_lt (hu.trans_lt hz) hz
  rw [he] at h
  simp only [regularizedLowerBlockGap,h]

end RicciFlow.VolumeDichotomy
