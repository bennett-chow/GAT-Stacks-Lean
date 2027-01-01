/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofNormalization

/-! Whole-proof implementation SOURCE, not yet compiled. The complex operator is
constructed from the SAME real operator graph through the produced physical isometry.
Its complex closure uses actual geometric J commutation, supplied by ActionContract. -/
noncomputable section
open Set
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance realSpace : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

/-- Inverse scalar decomposition in the actual real Hilbert carrier. -/
theorem inverse_complex_scale (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (z : ℂ) (y : Y) :
    T.symm (z • y) = z.re • T.symm y + z.im • J (T.symm y) := by
  apply T.injective
  rw [T.apply_symm_apply, map_add, map_smul, map_smul, hT, T.apply_symm_apply]
  exact complex_decomposition_of_real_action (fun r x => Complex.coe_smul r x) z y

/-- The actual transported graph as a COMPLEX submodule, with no new physical carrier. -/
def transportedOperatorGraph (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph) :
    Submodule ℂ (Y × Y) where
  carrier := {p | (T.symm p.1, T.symm p.2) ∈ A.graph}
  zero_mem' := by
    change (T.symm 0, T.symm 0) ∈ A.graph
    rw [map_zero]
    exact A.graph.zero_mem
  add_mem' := by
    intro p q hp hq
    change (T.symm (p.1 + q.1), T.symm (p.2 + q.2)) ∈ A.graph
    rw [map_add, map_add]
    exact A.graph.add_mem hp hq
  smul_mem' := by
    intro z p hp
    change (T.symm (z • p.1), T.symm (z • p.2)) ∈ A.graph
    rw [inverse_complex_scale T J hT, inverse_complex_scale T J hT]
    exact A.graph.add_mem (A.graph.smul_mem z.re hp)
      (A.graph.smul_mem z.im (hAJ _ _ hp))

/-- Single-valuedness is inherited from the ACTUAL real partial operator. -/
theorem transportedOperatorGraph_single (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph) :
    ∀ (p : Y × Y), p ∈ transportedOperatorGraph T J hT A hAJ → p.1 = 0 → p.2 = 0 := by
  intro p hp hp0
  change (T.symm p.1, T.symm p.2) ∈ A.graph at hp
  rw [hp0, map_zero] at hp
  obtain ⟨u, hu, hv⟩ := (A.mem_graph_iff).mp hp
  change A u = T.symm p.2 at hv
  have hu0 : u = 0 := Subtype.ext hu
  have hzero : T.symm p.2 = 0 := by rw [← hv, hu0, A.map_zero]
  apply T.symm.injective
  simpa only [map_zero] using hzero

/-- The exact native complex partial operator produced from that graph. -/
def transportedOperator (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph) : Y →ₗ.[ℂ] Y :=
  (transportedOperatorGraph T J hT A hAJ).toLinearPMap

/-- No fallback-to-zero relation: the produced operator's graph equals the exact graph. -/
theorem transportedOperator_graph (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph) :
    (transportedOperator T J hT A hAJ).graph = transportedOperatorGraph T J hT A hAJ :=
  Submodule.toLinearPMap_graph_eq _ (transportedOperatorGraph_single T J hT A hAJ)

/-- Both graph directions are preserved on the normalized physical realization. -/
theorem transportedOperator_graph_iff (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph) (x y : X) :
    (T x, T y) ∈ (transportedOperator T J hT A hAJ).graph ↔ (x, y) ∈ A.graph := by
  rw [transportedOperator_graph]
  change (T.symm (T x), T.symm (T y)) ∈ A.graph ↔ _
  rw [T.symm_apply_apply, T.symm_apply_apply]

/-- Closedness is carried by the existing topology, not by a replacement completion. -/
theorem transportedOperator_closed (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph) (hA : A.IsClosed) :
    (transportedOperator T J hT A hAJ).IsClosed := by
  rw [LinearPMap.IsClosed, transportedOperator_graph]
  exact hA.preimage ((T.symm.continuous.comp continuous_fst).prodMk
    (T.symm.continuous.comp continuous_snd))

/-- A simultaneous nonzero real rescaling preserves an actual complex graph relation. -/
theorem complex_graph_real_smul_iff (A : Y →ₗ.[ℂ] Y) {s : ℝ} (hs : s ≠ 0)
    (x y : Y) : (s • x, s • y) ∈ A.graph ↔ (x, y) ∈ A.graph := by
  have hc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simpa only [Prod.smul_mk, Complex.coe_smul] using
    (A.graph.smul_mem_iff hc (x := (x, y)))

/-- The original unnormalized physical realization has exactly the same operator graph. -/
theorem transportedOperator_physical_graph_iff (T : X ≃ₗᵢ[ℝ] Y)
    (F : X →L[ℝ] Y) (hF : ∀ x, T x = ((Real.sqrt 2)⁻¹ : ℝ) • F x)
    (J : X →L[ℝ] X) (hT : ∀ x, T (J x) = Complex.I • T x)
    (A : X →ₗ.[ℝ] X) (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph)
    (x y : X) :
    (F x, F y) ∈ (transportedOperator T J hT A hAJ).graph ↔ (x, y) ∈ A.graph := by
  have hs : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero
    (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  rw [← complex_graph_real_smul_iff _ hs, ← hF, ← hF]
  exact transportedOperator_graph_iff T J hT A hAJ x y
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
