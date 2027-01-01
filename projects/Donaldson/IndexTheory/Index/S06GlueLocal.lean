import IndexTheory.Index.S06GlueField
import IndexTheory.Index.ContinuousOrbitPhaseFrame
import IndexTheory.Index.GivenKernelOrientationCoordinates
import Mathlib.Tactic.Linter

/-!
# S06 glue, step B: the chart field is locally constant

For a positive phase chart `A` and a continuous kernel-orientation field over
`O ∩ equationFiber f g η` with `O` open, the chart field `S06GlueField.chartField` is locally
constant on the open parameter set `{v ∈ parameterDomain | x_v ∈ O}`.

The proof follows Codex's frame argument:
- the tangent coordinates of the chart form a continuous frame of the phase kernels
  (their ambient part is the derivative of the smooth parametrization);
- adding the orbit direction gives a continuous frame of the joined kernels
  (`ContinuousOrbitPhaseFrame.continuous_equationFrame`);
- in that frame the field has continuous coordinates
  (`GivenKernelOrientationCoordinates.continuous_coordinates`), hence locally constant ones,
  since orientations carry the discrete topology;
- `ContinuousOrbitPhaseFrame.orientation_coordinates` expresses the chart field as a fixed
  function of those coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.S06GlueLocal
open Set Topology Bundle Module Filter
open GivenKernelOrientationSection
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
open scoped ContDiff
open RegularFiberQuotientPatch PositivePhaseChartData
open SplitSubmersionLevelSet RegularPhaseSlice
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates PhaseFiberKernelTransport
open PhysicalEquivariantDerivative S06GlueField

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Pulling back an orientation along a linear equivalence and pushing it forward again. -/
theorem map_symm_map {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {ι : Type*} (e : M ≃ₗ[ℝ] N) (o : Orientation ℝ M ι) :
    Orientation.map ι e.symm (Orientation.map ι e o) = o := by
  rw [← Orientation.map_symm]
  exact (Orientation.map ι e).symm_apply_apply o

omit [IsScalarTower ℝ ℂ E] [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- The parametrization of a positive phase chart is smooth on its parameter domain. -/
theorem parametrization_contDiffOn {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}
    (A : Data f g u ψ a) (η : Z) :
    ContDiffOn ℝ ∞ (parametrization A.chart ((0,0),η)) (parameterDomain A.chart ((0,0),η)) :=
  A.inverse_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hv => hv)

omit [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F] in
/-- **Step B.** The chart field is locally constant on the open set of parameters whose
representatives lie in the open set `O` carrying the continuous field. -/
theorem chartField_eventually_eq {V κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (A : Data f g u ψ a) (η : Z)
    (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
    (heq : ∀ (z : Circle) (x : P × E),
      joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
    (O : Set (P × E)) (hOo : IsOpen O)
    (ZK : VectorBundleCore ℝ ↥(O ∩ equationFiber f g η) V κ)
    (eK : ∀ x : ↥(O ∩ equationFiber f g η), V ≃L[ℝ] (fderiv ℝ (joined f g η) x.val).ker)
    (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val))
    (hbase : ∀ z, (HK z).val.1 = z.1)
    (he : ∀ x w, (HK ⟨x,w⟩).val.2 = (eK x w : P × E))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (oK : ∀ x : ↥(O ∩ equationFiber f g η),
      Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    (hoK : Continuous (sectionRay
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val) ZK eK hdim oK))
    {ιK : Type*} [Fintype ιK] [DecidableEq ιK]
    (bV : Module.Basis ιK ℝ (derivative f g u ψ a).ker) (σ : Fin 1 ⊕ ιK ≃ Fin n)
    {v₀ : (derivative f g u ψ a).ker} (hv₀ : v₀ ∈ parameterDomain A.chart ((0,0),η))
    (hx₀ : parametrization A.chart ((0,0),η) v₀ ∈ O) :
    ∀ᶠ v in 𝓝 v₀, ∃ (hv : v ∈ parameterDomain A.chart ((0,0),η))
      (hx : parametrization A.chart ((0,0),η) v ∈ O),
      chartField hf hg A η U heq O oK bV σ v hv hx =
        chartField hf hg A η U heq O oK bV σ v₀ hv₀ hx₀ := by
  classical
  let par := parametrization A.chart ((0,0),η)
  have hsm : ContDiffOn ℝ ∞ par (parameterDomain A.chart ((0,0),η)) :=
    parametrization_contDiffOn A η
  let X : Set (derivative f g u ψ a).ker := parameterDomain A.chart ((0,0),η) ∩ par ⁻¹' O
  have hXo : IsOpen X :=
    hsm.continuousOn.isOpen_inter_preimage (isOpen_parameterDomain _ _) hOo
  let fX : X → ↥(O ∩ equationFiber f g η) := fun v =>
    ⟨par v.val, v.property.2, parametrization_mem_fiber A η v.property.1⟩
  have hfX : Continuous fX :=
    (hsm.continuousOn.comp_continuous continuous_subtype_val
      (fun v => v.property.1)).subtype_mk _
  let H := joined f g η
  have hd := (joined_contDiff f g hf hg η).differentiable (by simp)
  let A' : X → (P × E) →L[ℝ] (F × Z) := fun v => fderiv ℝ H (fX v).val
  let L' : X → (P × E) →L[ℝ] ℝ := fun _ => phaseFunctional (innerSL ℂ ψ)
  let w' : X → P × E := fun v => orbitVector ((fX v).val.1, u + (fX v).val.2)
  have hw' : ∀ v, A' v (w' v) = 0 := fun v =>
    orbit_tangent H u (hd _) (joined_parametrization A η v.property.1) U heq
  have hL' : ∀ v, L' v (w' v) ≠ 0 := fun v => phase_orbitVector_ne A η v.property.1
  let kf : ∀ v : X, (derivative f g u ψ a).ker ≃L[ℝ] ((A' v).prod (L' v)).ker := fun v =>
    tangentCoordinates f g hf hg u (innerSL ℂ ψ) A.chart A.chart_eq A.inverse_smooth η
      v.property.1
  have hkf : Continuous (fun v : X =>
      ((A' v).prod (L' v)).ker.subtypeL.comp (kf v).toContinuousLinearMap) := by
    have hfd : Continuous (fun v : X => fderiv ℝ par v.val) :=
      (hsm.continuousOn_fderiv_of_isOpen (isOpen_parameterDomain _ _) (by simp)).comp_continuous
        continuous_subtype_val (fun v => v.property.1)
    convert hfd using 1
    funext v
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have hwt : Continuous w' := by
    change Continuous (fun v : X => ((0 : P), Complex.I • (u + (fX v).val.2)))
    exact continuous_const.prodMk (continuous_const.smul (continuous_const.add
      (continuous_snd.comp (continuous_subtype_val.comp hfX))))
  -- the fixed model identification at the base point
  have hX₀ : v₀ ∈ X := ⟨hv₀, hx₀⟩
  let x₀ : X := ⟨v₀, hX₀⟩
  let c : V ≃L[ℝ] ℝ × (derivative f g u ψ a).ker :=
    (eK (fX x₀)).trans
      ((OrbitDirectionKernelSplit.split (A' x₀) (L' x₀) (w' x₀) (hw' x₀) (hL' x₀)).symm.trans
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (kf x₀).symm))
  let eqF := ContinuousOrbitPhaseFrame.equationFrame A' L' w' hw' hL' kf c
  have hk := ContinuousOrbitPhaseFrame.continuous_equationFrame A' L' w' hw' hL' kf c hwt hkf
  let gc : X → Orientation ℝ V (Fin n) := fun v =>
    Orientation.map (Fin n) (eqF v).symm.toLinearEquiv (oK (fX v))
  have hgc : Continuous gc :=
    GivenKernelOrientationCoordinates.continuous_coordinates
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val)
      ZK eK HK hbase he fX hfX eqF hk hdim (fun v => oK (fX v)) (hoK.comp hfX)
  let Φ : Orientation ℝ V (Fin n) → Orientation ℝ (derivative f g u ψ a).ker ιK := fun q =>
    DifferentialGeometry.Topology.Manifold.splitInducedOrientation (Module.Basis.singleton (Fin 1) ℝ)
      bV σ c.symm.toLinearEquiv q
  have hcf : ∀ v : X, chartField hf hg A η U heq O oK bV σ v.val v.property.1 v.property.2 =
      Φ (gc v) := by
    intro v
    have h := ContinuousOrbitPhaseFrame.orientation_coordinates A' L' w' hw' hL' kf c bV
      (fun v => bV.map (kf v).toLinearEquiv) σ v (oK (fX v))
    exact (congrArg (Orientation.map ιK (kf v).symm.toLinearEquiv) h).trans
      (map_symm_map (kf v).toLinearEquiv _)
  let _ : DiscreteTopology (Orientation ℝ V (Fin n)) := ⟨rfl⟩
  have hpre : IsOpen (gc ⁻¹' {gc x₀}) := (isOpen_discrete {gc x₀}).preimage hgc
  have hW : IsOpen (Subtype.val '' (gc ⁻¹' {gc x₀})) := hXo.isOpenMap_subtype_val _ hpre
  have hv₀W : v₀ ∈ Subtype.val '' (gc ⁻¹' {gc x₀}) := ⟨x₀, rfl, rfl⟩
  filter_upwards [hW.mem_nhds hv₀W] with v hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨w.property.1, w.property.2, ?_⟩
  rw [hcf w, hcf x₀]
  exact congrArg Φ hw

end IndexTheory.Index.S06GlueLocal

#lint- only unusedArguments simpNF checkType synTaut
