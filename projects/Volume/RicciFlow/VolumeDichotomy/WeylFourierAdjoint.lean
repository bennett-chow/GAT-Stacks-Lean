/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiEuclidean

/-! # Complex test functions for the distributional heat equation -/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy
namespace ParabolicFourier

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Real directional derivative of a real or complex amplitude. -/
def dir (v : Z) (f : Z → V) (z : Z) : V := fderiv ℝ f z v

theorem dir_smoothOn {S : Set Z} (hS : IsOpen S) {f : Z → V} (hf : ContDiffOn ℝ ∞ f S)
    (v : Z) : ContDiffOn ℝ ∞ (dir v f) S :=
  (hf.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const

theorem dir_twice {f : Z → V} {z : Z} (hf : ContDiffAt ℝ ∞ f z) (v w : Z) :
    dir v (dir w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt_one
  change fderiv ℝ (fun y => fderiv ℝ f y w) z v = _
  rw [fderiv_clm_apply hd (differentiableAt_const (c := w))]
  simp

theorem dir_comp_linear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {f : Z → V} {z : Z} (h : DifferentiableAt ℝ f z) (v : Z) :
    dir v (fun y => L (f y)) z = L (dir v f z) := by
  exact DFunLike.congr_fun (L.hasFDerivAt.comp z h.hasFDerivAt).fderiv v

theorem dir_twice_comp_linear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {f : Z → V} {S : Set Z} (hS : IsOpen S) {z : Z} (hz : z ∈ S)
    (h : ContDiffOn ℝ ∞ f S) (v w : Z) :
    dir v (dir w (fun y => L (f y))) z = L (dir v (dir w f) z) := by
  have he : dir w (fun y => L (f y)) =ᶠ[𝓝 z] fun y => L (dir w f y) := by
    filter_upwards [hS.mem_nhds hz] with y hy
    exact dir_comp_linear L ((h.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)) w
  exact (DFunLike.congr_fun he.fderiv_eq v).trans
    (dir_comp_linear L (((dir_smoothOn hS h w).contDiffAt (hS.mem_nhds hz)).differentiableAt
      (by simp)) v)

theorem dir_mul {f g : Z → ℂ} {z : Z} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Z) :
    dir v (fun y => f y * g y) z = dir v f z * g z + f z * dir v g z := by
  change fderiv ℝ (fun y => f y * g y) z v = _
  rw [fderiv_fun_mul hf hg]
  simp [dir, smul_eq_mul, mul_comm, add_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "X" => ℝ × E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Transpose heat operator on complex test amplitudes for real coefficients. -/
def adjoint (A : X → Matrix Idx Idx ℝ) (β : X → Idx → ℝ) (φ : X → ℂ) (p : X) : ℂ :=
  -(∑ i, ∑ j, dir (0, chartModelBasis E j) (dir (0, chartModelBasis E i)
    (fun z => (A z i j : ℂ) * φ z)) p) -
    (∑ k, dir (0, chartModelBasis E k) (fun z => (β z k : ℂ) * φ z) p) - dir (1,0) φ p

/-- Real-linear projection of the complex adjoint agrees with the exact real test operator. -/
theorem adjoint_linear (L : ℂ →L[ℝ] ℝ) {Ω : Set X} (hΩ : IsOpen Ω) {z : X} (hz : z ∈ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {φ : X → ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun p => β p i) Ω) (hφ : ContDiff ℝ ∞ φ) :
    L (adjoint A β φ z) = positiveSourceIshiiEuclideanAdjoint A β (fun p => L (φ p)) z := by
  have proj (a : X → ℝ) : (fun p => L ((a p : ℂ) * φ p)) = fun p => a p * L (φ p) := by
    funext p
    simpa only [Complex.real_smul, smul_eq_mul] using L.map_smul (a p) (φ p)
  have one (a : X → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (v : X) :
      L (dir v (fun p => (a p : ℂ) * φ p) z) = dir v (fun p => a p * L (φ p)) z := by
    rw [← proj]
    apply (dir_comp_linear L _ _).symm
    exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn ha).mul hφ.contDiffOn).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have two (a : X → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (v w : X) :
      L (dir v (dir w (fun p => (a p : ℂ) * φ p)) z) =
        fderiv ℝ (fderiv ℝ (fun p => a p * L (φ p))) z v w := by
    have H : ContDiffOn ℝ ∞ (fun p => (a p : ℂ) * φ p) Ω :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).mul hφ.contDiffOn
    rw [← dir_twice_comp_linear L hΩ hz H, proj, dir_twice]
    exact (ha.mul (L.contDiff.comp hφ).contDiffOn).contDiffAt (hΩ.mem_nhds hz)
  have twoA (i j : Idx) := two (fun p => A p i j) (hA i j)
    (0,chartModelBasis E j) (0,chartModelBasis E i)
  have oneB (k : Idx) := one (fun p => β p k) (hβ k) (0,chartModelBasis E k)
  have ht := dir_comp_linear L (hφ.differentiable (by simp) z) ((1,0) : X)
  simp only [adjoint, map_sub, map_neg, map_sum, positiveSourceIshiiEuclideanAdjoint]
  simp_rw [twoA, oneB]
  rw [← ht]
  rfl

end ParabolicFourier
end RicciFlow.VolumeDichotomy
