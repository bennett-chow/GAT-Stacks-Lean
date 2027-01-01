/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.CommonSubsequence
import RicciFlow.Analysis.Calculus.MixedJetLipschitz
import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap

/-! # One uniformly convergent subsequence of all actual mixed jets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Calculus.Compactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform bounds of all actual mixed jets on one compact convex cylinder
produce one subsequence for all time and spatial orders. The output jets are
continuous limits of the actual derivatives; their derivative compatibility
is a separate conclusion to establish before claiming smooth PDE compactness. -/
theorem exists_uniform_mixed_jet_subsequence
    {J : Set ℝ} {U V : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hconvJ : Convex ℝ J) (hcompactJ : IsCompact J)
    (hU : IsOpen U) (hconvV : Convex ℝ V) (hcompactV : IsCompact V) (hVU : V ⊆ U)
    (f : ℕ → ℝ → E → ℝ)
    (hf : ∀ n, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (J ×ˢ U))
    (C : ℕ → ℕ → ℝ≥0)
    (hbound : ∀ k m n, ∀ t ∈ J, ∀ x ∈ V, ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => f n s y) J t) x‖ ≤ C k m) :
    ∃ (φ : ℕ → ℕ)
      (g : ∀ p : ℕ × ℕ, C(J ×ˢ V, E [×p.2]→L[ℝ] ℝ)), StrictMono φ ∧
      ∀ p, TendstoUniformly
        (fun n (z : J ×ˢ V) => iteratedFDeriv ℝ p.2
          (fun y => iteratedDerivWithin p.1 (fun s => f (φ n) s y) J z.val.1) z.val.2)
        (g p) atTop := by
  let D := J ×ˢ V
  let : CompactSpace D := isCompact_iff_compactSpace.mp (hcompactJ.prod hcompactV)
  have hlip (p : ℕ × ℕ) (n : ℕ) : LipschitzWith (C (p.1 + 1) p.2 + C p.1 (p.2 + 1))
      (fun z : D => iteratedFDeriv ℝ p.2
        (fun y => iteratedDerivWithin p.1 (fun s => f n s y) J z.val.1) z.val.2) :=
    (lipschitzOnWith_mixed_jet hJ hacc hconvJ hU hconvV hVU (hf n) p.1 p.2
      (C (p.1 + 1) p.2) (C p.1 (p.2 + 1))
      (hbound (p.1 + 1) p.2 n) (hbound p.1 (p.2 + 1) n)).to_restrict
  let F (p : ℕ × ℕ) (n : ℕ) : C(D, E [×p.2]→L[ℝ] ℝ) :=
    ⟨fun z => iteratedFDeriv ℝ p.2
      (fun y => iteratedDerivWithin p.1 (fun s => f n s y) J z.val.1) z.val.2,
      (hlip p n).continuous⟩
  have hequi (p : ℕ × ℕ) : Equicontinuous (fun n => (F p n : D → _)) :=
    (LipschitzWith.uniformEquicontinuous _ _ (hlip p)).equicontinuous
  have hb (p : ℕ × ℕ) (z : D) : ∃ B : ℝ, ∀ n, ‖F p n z‖ ≤ B :=
    ⟨C p.1 p.2, fun n => hbound p.1 p.2 n z.val.1 z.property.1 z.val.2 z.property.2⟩
  let (p : ℕ × ℕ) : FiniteDimensional ℝ (E [×p.2]→L[ℝ] ℝ) :=
    DifferentialGeometry.CheegerGromovCompactness.cmm_finiteDimensional p.2
  exact exists_common_uniform_subsequence F hequi hb

end RicciFlow.Analysis.Calculus.Compactness
