import IndexTheory.SpinCIndex.RadialTransportCoherence

/-! Radial coherence of a SLICE of the SAME joint center transport.
The forward atlas law is obtained by a constant-center smooth embedding.
No fixed-center transport witness is reselected. -/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProJointRadialCoherenceConsumer

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens D)
  (Φ : M → D → M)
  (T : ∀ t : ℝ, ∀ a : S × U,
    V (Φ a.1 ((0 : ℝ) • (a.2 : D))) ≃L[ℝ] V (Φ a.1 (t • (a.2 : D))))

/-- Holding the center fixed in the SAME joint atlas law gives the exact
forward law required by radial uniqueness for that slice. -/
theorem contMDiffOn_jointTransport_slice
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e]
    (hTf : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))).prod 𝓘(ℝ, F))
      (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (ℝ × (S × U)) × F =>
        (⟨Φ z.1.2.1 (z.1.1 • (z.1.2.2 : D)), T z.1.1 z.1.2
          (e.symmL ℝ (Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : D))) z.2)⟩ : TotalSpace F V))
      {z | z.1.1 ∈ Icc 0 1 ∧ Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : D)) ∈ e.baseSet})
    (p : S) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (ℝ × U) × F =>
        (⟨Φ p (z.1.1 • (z.1.2 : D)), T z.1.1 (p, z.1.2)
          (e.symmL ℝ (Φ p ((0 : ℝ) • (z.1.2 : D))) z.2)⟩ : TotalSpace F V))
      {z | z.1.1 ∈ Icc 0 1 ∧ Φ p ((0 : ℝ) • (z.1.2 : D)) ∈ e.baseSet} := by
  have harg : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F))
      ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))).prod 𝓘(ℝ, F)) ∞
      (fun z : (ℝ × U) × F => ((z.1.1, (p, z.1.2)), z.2)) :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_fst))).prodMk contMDiff_snd
  exact hTf.comp harg.contMDiffOn (fun _ hz => hz)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- Scaling coherence is derived for the SAME joint family at every center.
Only vector and time scale; the original center and connection stay fixed. -/
theorem jointRadialTransport_scaling_heq
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hU : StarConvex ℝ 0 (U : Set D))
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, D)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set D)))
    (hT₀ : ∀ a : S × U, ∀ v : V (Φ a.1 ((0 : ℝ) • (a.2 : D))), T 0 a v = v)
    (hTf : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, D))).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : (ℝ × (S × U)) × F =>
          (⟨Φ z.1.2.1 (z.1.1 • (z.1.2.2 : D)), T z.1.1 z.1.2
            (e.symmL ℝ (Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : D))) z.2)⟩ : TotalSpace F V))
        {z | z.1.1 ∈ Icc 0 1 ∧ Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : D)) ∈ e.baseSet})
    (hTpar : ∀ a : S × U, ∀ v : V (Φ a.1 ((0 : ℝ) • (a.2 : D))), ∀ t ∈ Icc 0 1,
      cov.derivAlongWithin (fun s : ℝ => Φ a.1 (s • (a.2 : D)))
        (fun s => T s a v) (Icc 0 1) t = 0)
    (p : S) (v : U) (r : ℝ) (hr : r ∈ Icc 0 1)
    (ξ : V (Φ p ((0 : ℝ) • (v : D))))
    (η : V (Φ p ((0 : ℝ) • (r • (v : D))))) (hηξ : HEq η ξ) :
    ∀ t ∈ Icc 0 1,
      HEq (T t (p, ⟨r • (v : D), hU.smul_mem v.property hr.1 hr.2⟩) η)
        (T (r * t) (p, v) ξ) := by
  have hΦp : ContMDiffOn 𝓘(ℝ, D) I ∞ (Φ p) U :=
    hΦ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hv => ⟨p.property, hv⟩)
  exact radialTransport_scaling_heq cov hcov U hU hΦp
    (fun t v => T t (p, v)) (fun v => hT₀ (p, v))
    (fun e he => contMDiffOn_jointTransport_slice S U Φ T e (@hTf e he) p)
    (fun v => hTpar (p, v)) v r hr ξ η hηξ

#check @contMDiffOn_jointTransport_slice
#print axioms contMDiffOn_jointTransport_slice
#check @jointRadialTransport_scaling_heq
#print axioms jointRadialTransport_scaling_heq
end IndexTheory.SpinCIndex.ProJointRadialCoherenceConsumer
