/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.BinaryCurvature

/-! Curvature of all genuine tensor powers, including degree zero. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
namespace HermitianCurvatureCandidates
universe uE uM uV uW
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := HermitianCurvatureGeometry.compatibleRealIsManifold
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The pointwise repeated-tensor norm law does not require a global section. -/
theorem power_norm_vector (m : ℕ) (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (x : M) (v : V x) :
    powerInner (canonicalPowerMetric m h hh) x
      (PiTensorProduct.tprod ℂ (fun _ : Fin m => v))
      (PiTensorProduct.tprod ℂ (fun _ : Fin m => v)) = h.inner x v v ^ m := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  rw [canonicalPowerMetric_frame m h hh x e]
  simp only [coordinate_tprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [inner_coordinate_diagonal h hh x e v, mul_pow]
  rw [real_inner_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq, map_pow]
  ring

/-- Degree-zero and positive tensor powers obey the same produced curvature law. -/
theorem canonicalPowerMetric_curvature (m : ℕ)
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (Rh : DifferentialForm 𝓘(ℝ, E) M 2) (hRh : CurvatureLaw h Rh) :
  let G := sharedPowerGeometry (E := E) (V := V) m
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  CurvatureLaw (canonicalPowerMetric m h hh) ((m : ℝ) • Rh) := by
  let G := sharedPowerGeometry (E := E) (V := V) m
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  let g := canonicalPowerMetric m h hh
  have hg : Hermitian g := canonicalPowerMetric_hermitian m h hh
  obtain ⟨Rg, hRg, _⟩ := canonical_contract_restricted (E := E) (F := ℂ)
    (V := GlobalHermitianTensorPower.PowerFiber (V := V) m) (by simp) g hg
  have heq : Rg = (m : ℝ) • Rh := by
    apply ContMDiffSection.ext
    intro x
    let qE := modelIso E
    let e := linearChart qE x
    let b := trivializationAt ℂ V x
    let U := e.target ∩ e.symm ⁻¹' b.baseSet
    let s := chartFrame (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
    have hU : IsOpen U := e.isOpen_inter_preimage_symm b.open_baseSet
    have hx := mem_linearChart_source qE x
    have hz : e x ∈ U := ⟨e.map_source hx, by
      simpa only [mem_preimage, e.left_inv hx] using mem_baseSet_trivializationAt ℂ V x⟩
    have ha := (linearChart_symm_complex qE x).mono (inter_subset_left : U ⊆ e.target)
    have hs0 := chartFrame_contMDiffOn (E := E) (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
    have hs := hs0.comp ha (fun y hy => hy.2)
    have hsn : ∀ y ∈ U, s (e.symm y) ≠ 0 := fun y hy => chartFrame_ne_zero _ x _ hy.2
    have ht0 : ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
        (fun y => TotalSpace.mk' ℂ y (powerSection m s y)) b.baseSet := by
      intro y hy
      exact (powerSection_contMDiffAt_atlas m G (sharedPowerGeometry_atlas m) s y
        (hs0.contMDiffAt (b.open_baseSet.mem_nhds hy))).contMDiffWithinAt
    have ht := ht0.comp ha (fun y hy => hy.2)
    have htn : ∀ y ∈ U, powerSection m s (e.symm y) ≠ 0 := by
      intro y hy he
      have hp := pow_pos (h.pos _ _ (hsn y hy)) m
      have hn := power_norm_vector m h hh (e.symm y) (s (e.symm y))
      change g.inner (e.symm y) (powerSection m s (e.symm y))
        (powerSection m s (e.symm y)) = _ at hn
      rw [he, map_zero] at hn
      exact (ne_of_gt hp) hn.symm
    have hr := hRh.1 _ U hU e.symm ha (fun y => s (e.symm y)) hs hsn (e x) hz
    have htR := hRg.1 _ U hU e.symm ha (fun y => powerSection m s (e.symm y))
      ht htn (e x) hz
    have hw : (fun y => -Real.log (g.inner (e.symm y)
        (powerSection m s (e.symm y)) (powerSection m s (e.symm y)))) =
        (m : ℝ) • (fun y => -Real.log (h.inner (e.symm y) (s (e.symm y)) (s (e.symm y)))) := by
      funext y
      change -Real.log (powerInner g (e.symm y)
        (PiTensorProduct.tprod ℂ (fun _ => s (e.symm y)))
        (PiTensorProduct.tprod ℂ (fun _ => s (e.symm y)))) = _
      rw [power_norm_vector, Real.log_pow]
      simp only [Pi.smul_apply, smul_eq_mul, mul_neg]
    rw [hw, ddC_smul, ← hr, e.left_inv hx] at htR
    have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) :=
      ⟨(isStandardChartFor_linearChart qE x).1.mdifferentiableOn (by simp),
        (isStandardChartFor_linearChart qE x).2.1.mdifferentiableOn (by simp)⟩
    have hinv := hd.symm_comp_deriv hx
    apply ContinuousAlternatingMap.ext
    intro v
    have hval := congrArg (fun T : RealForm (Module.finrank ℂ E) 2 =>
      T (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x (v i))) htR
    have hv : (fun i => mfderiv 𝓘(ℝ, Model (Module.finrank ℂ E)) 𝓘(ℝ, E) e.symm (e x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x (v i))) = v := by
      funext i
      exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x => A (v i)) hinv
    exact (congrArg (Rg x) hv).symm.trans
      (hval.trans (congrArg (fun r : ℝ => (m : ℝ) * r) (congrArg (Rh x) hv)))
  rw [← heq]
  exact hRg

/-- One geometry-first power system, with every native metric and curvature identity. -/
theorem power_contract_restricted :
    HermitianLineCurvatureOriginal.PowerContract (E := E) (V := V) := by
  refine ⟨fun m => sharedPowerGeometry_atlas m, sharedPowerGeometry_unit_first, ?_⟩
  intro h hh
  obtain ⟨Rh, hRh, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := V)
    (by simp) h hh
  exact ⟨Rh, fun m => (m : ℝ) • Rh, hRh, fun m => canonicalPowerMetric_law m h hh,
    fun l m => canonicalPowerMetric_multiplication l m h hh, fun _ => rfl,
    (by simp), (by simp), fun m => canonicalPowerMetric_curvature m h hh Rh hRh⟩
end HermitianCurvatureCandidates
