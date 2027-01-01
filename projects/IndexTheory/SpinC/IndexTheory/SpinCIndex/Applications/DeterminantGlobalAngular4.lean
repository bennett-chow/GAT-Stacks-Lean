import IndexTheory.SpinCIndex.Applications.DeterminantAngularChartDerivative4
import IndexTheory.SpinCIndex.Applications.DeterminantTotalSpaceGeometry4

/-! A chart-independent angular covector on the ORIGINAL punctured determinant
bundle, using actual chart derivatives. Values on the zero section are only
an auxiliary totalization; no compatibility or smoothness there is claimed.
Connection regularity and the bundled smooth differential form are supplied
in the separate DeterminantAngularSmooth4 module. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantGlobalAngular4
open IndexTheory.Index.Spin4 DeterminantAngularOverlap4 DeterminantAngularChartDerivative4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- Pull back the actual local angular covector through the original bundle chart. -/
def chartAngularCovector (i : ι) (p : C.determinantCore.TotalSpace) :
    TangentSpace (I.prod 𝓘(ℝ, ℂ)) p →L[ℝ] ℝ :=
  (localAngularCovector A i p.proj (C.determinantCore.localTriv i p).2).comp
    (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (C.determinantCore.localTriv i) p)

private theorem localTriv_fiber_ne_zero (i : ι) (p : C.determinantCore.TotalSpace)
    (hp : p.snd ≠ 0) : (C.determinantCore.localTriv i p).2 ≠ 0 := by
  intro hz
  have h := DeterminantTotalSpaceGeometry4.localTriv_norm_sq C i p
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have hnorm : ‖p.snd‖ = 0 := by
    change 0 = ‖p.snd‖ ^ 2 at h
    nlinarith [norm_nonneg p.snd]
  exact hp (norm_eq_zero.mp hnorm)

theorem chartAngularCovector_eq (i j : ι) (p : C.determinantCore.TotalSpace)
    (hp : p.proj ∈ C.baseSet i ∩ C.baseSet j) (hz : p.snd ≠ 0) :
    chartAngularCovector A i p = chartAngularCovector A j p := by
  let e := C.determinantCore.localTriv i
  let f := C.determinantCore.localTriv j
  have he : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ e p :=
    e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp.1)
  have hf : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ f p :=
    f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hp.2)
  have hei : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞
      e.toOpenPartialHomeomorph.symm (e p) :=
    e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hp.1))
  have hback : e.toOpenPartialHomeomorph.symm (e p) = p := e.left_inv hp.1
  have ht : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞
      (bundleChartTransition C i j) (e p) := by
    exact (hback ▸ hf).comp (e p) hei
  have heq : bundleChartTransition C i j ∘ e =ᶠ[𝓝 p] f := by
    filter_upwards [e.open_source.mem_nhds hp.1] with q hq
    change f (e.toOpenPartialHomeomorph.symm (e q)) = f q
    exact congrArg (fun r => f r) (e.left_inv hq)
  have hd := mfderiv_comp p (ht.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq] at hd
  ext V
  have h := localAngularCovector_bundleChart_pullback C A i j p.proj hp
    (localTriv_fiber_ne_zero i p hz)
    ((mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p V).1)
    ((mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p V).2)
  have hfiber := congrArg Prod.snd
    (bundleChartTransition_eq_chartTransition C i j p.proj hp (e p).2)
  change (f (e.toOpenPartialHomeomorph.symm (e p))).2 =
    (spinCDeterminant (C.transition i j p.proj) : ℂ) * (e p).2 at hfiber
  rw [hback] at hfiber
  rw [← hfiber] at h
  change localAngularCovector A j p.proj (f p).2
    ((mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (bundleChartTransition C i j) (e p)).comp
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p) V) = _ at h
  rw [← hd] at h
  exact h.symm

/-- The globally defined covector uses the original bundle's chosen chart.
Its independence of this choice is asserted on the punctured total space. -/
def angularCovector (p : C.determinantCore.TotalSpace) :
    TangentSpace (I.prod 𝓘(ℝ, ℂ)) p →L[ℝ] ℝ :=
  chartAngularCovector A (C.indexAt p.proj) p

theorem angularCovector_eq_chart (i : ι) (p : C.determinantCore.TotalSpace)
    (hp : p.proj ∈ C.baseSet i) (hz : p.snd ≠ 0) :
    angularCovector A p = chartAngularCovector A i p :=
  chartAngularCovector_eq A (C.indexAt p.proj) i p ⟨C.mem_baseSet_at p.proj,hp⟩ hz

/-- The literal chart pullback is the logarithmic derivative of its fiber
coordinate plus the pulled-back connection coefficient. -/
theorem chartAngularCovector_eq_logarithmic (i : ι) (p : C.determinantCore.TotalSpace)
    (hp : p.proj ∈ C.baseSet i) :
    chartAngularCovector A i p =
      (-1 / (2 * Real.pi)) • Complex.imCLM.comp
        (((C.determinantCore.localTriv i p).2)⁻¹ •
          mvfderiv (I.prod 𝓘(ℝ, ℂ)) (fun q => (C.determinantCore.localTriv i q).2) p +
          (A.determinantForm i p.proj).comp
            (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (fun q : C.determinantCore.TotalSpace => q.proj) p)) := by
  let e := C.determinantCore.localTriv i
  have he : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p :=
    ((e.contMDiffOn (n := ∞)).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfst := mfderiv_comp p (mdifferentiableAt_fst (x := e p)) he
  have hsnd := mfderiv_comp p (mdifferentiableAt_snd (x := e p)) he
  rw [mfderiv_fst] at hfst
  rw [mfderiv_snd] at hsnd
  ext V
  have hX := congrArg (fun L => L V) hfst
  have hv := congrArg (fun L => L V) hsnd
  change mfderiv (I.prod 𝓘(ℝ, ℂ)) I
    (fun q : C.determinantCore.TotalSpace => q.proj) p V =
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p V).1 at hX
  change mvfderiv (I.prod 𝓘(ℝ, ℂ)) (fun q => (e q).2) p V =
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p V).2 at hv
  change (-1 / (2 * Real.pi)) * (((e p).2)⁻¹ *
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p V).2).im +
      (-1 / (2 * Real.pi)) * (A.determinantForm i p.proj
        (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) e p V).1).im = _
  change _ = (-1 / (2 * Real.pi)) * ((((e p).2)⁻¹ *
      mvfderiv (I.prod 𝓘(ℝ, ℂ)) (fun q => (e q).2) p V) +
      A.determinantForm i p.proj
        (mfderiv (I.prod 𝓘(ℝ, ℂ)) I
          (fun q : C.determinantCore.TotalSpace => q.proj) p V)).im
  rw [hX, hv, Complex.add_im, mul_add]

/-- The original determinant total space with precisely its zero section removed. -/
def puncturedTotalSpace (C : SpinCCocycle4 I M ι) : TopologicalSpace.Opens C.determinantCore.TotalSpace where
  carrier := {p | p.snd ≠ 0}
  is_open' := by
    have heq : {p : C.determinantCore.TotalSpace | p.snd ≠ 0} =
        (DeterminantTotalSpaceGeometry4.fiberNormSq C) ⁻¹' ({0}ᶜ : Set ℝ) := by
      ext p
      simp [DeterminantTotalSpaceGeometry4.fiberNormSq]
    rw [heq]
    exact isOpen_compl_singleton.preimage
      (DeterminantTotalSpaceGeometry4.fiberNormSq_contMDiff C).continuous

end IndexTheory.SpinCIndex.DeterminantGlobalAngular4
