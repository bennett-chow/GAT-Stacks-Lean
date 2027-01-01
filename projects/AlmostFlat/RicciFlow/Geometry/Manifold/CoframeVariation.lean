/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeVectorField
import RicciFlow.Analysis.Calculus.OneFormVariation

/-! # Actual parameter variation for a manifold Maurer--Cartan coframe

The calculation takes place in one actual realization chart near the point
under consideration. Thus the target need not carry a group structure.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual pullback of a manifold coframe satisfies its transverse
variation equation wherever its time component is the prescribed velocity.
The target MC equation and chart pullback law are genuine differential
identities; no group or abstract connection is used. -/
theorem hasDerivAt_coframe_pullback_parameter
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y →L[ℝ] E)
    (hf : ∀ i, ∀ y ∈ (f i).source,
      (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) = omega y)
    (B : E →L[ℝ] E →L[ℝ] E)
    (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
      fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
    (γ : ℝ × P → M) (b : ℝ × P → E)
    {S : Set (ℝ × P)} (hS : IsOpen S)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × P) I ∞ γ S)
    (hode : ∀ q ∈ S, omega (γ q) (mfderiv 𝓘(ℝ, ℝ × P) I γ q (1, 0)) = b q)
    {t : ℝ} {x : P} (htx : (t, x) ∈ S) (v : P) :
    HasDerivAt (fun s => omega (γ (s, x))
      (mfderiv 𝓘(ℝ, ℝ × P) I γ (s, x) (0, v)))
      (fderiv ℝ b (t, x) (0, v) -
        B (b (t, x)) (omega (γ (t, x))
          (mfderiv 𝓘(ℝ, ℝ × P) I γ (t, x) (0, v)))) t := by
  obtain ⟨i, hi⟩ := hcover (γ (t, x))
  let U := S ∩ γ ⁻¹' (f i).source
  have hU : IsOpen U := hγ.continuousOn.isOpen_inter_preimage hS (f i).open_source
  have htu : (t, x) ∈ U := ⟨htx, hi⟩
  let c : ℝ × P → Q := (f i) ∘ γ
  have hc : ContDiffOn ℝ ∞ c U := contMDiffOn_iff_contDiffOn.mp
    ((f i).contMDiffOn.comp (hγ.mono inter_subset_left) (fun _ hq => hq.2))
  have hpull (q : ℝ × P) (hq : q ∈ U) (w : ℝ × P) :
      theta (c q) (fderiv ℝ c q w) =
        omega (γ q) (mfderiv 𝓘(ℝ, ℝ × P) I γ q w) := by
    have hcomp := mfderiv_comp q
      (((f i).contMDiffOn.contMDiffAt ((f i).open_source.mem_nhds hq.2)).mdifferentiableAt
        (by simp))
      ((hγ.contMDiffAt (hS.mem_nhds hq.1)).mdifferentiableAt (by simp))
    have hcomp' : fderiv ℝ c q = (mfderiv I 𝓘(ℝ, Q) (f i) (γ q)).comp
        (mfderiv 𝓘(ℝ, ℝ × P) I γ q) := by
      simpa only [mfderiv_eq_fderiv] using! hcomp
    rw [hcomp']
    exact congrArg (fun T : F →L[ℝ] E =>
      T (mfderiv 𝓘(ℝ, ℝ × P) I γ q w)) (hf i (γ q) hq.2)
  have hd := hasDerivAt_oneForm_pullback_parameter theta htheta B (hMC i)
    c b hU hc (fun q hq => (f i).toPartialEquiv.map_source hq.2)
    (fun q hq => (hpull q hq (1, 0)).trans (hode q hq.1)) htu v
  rw [hpull _ htu (0, v)] at hd
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ s in 𝓝 t, (s, x) ∈ U :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hU.mem_nhds htu)
  filter_upwards [hn] with s hs
  exact (hpull _ hs (0, v)).symm

end LocalCoframe
