import Continuation.SignatureJointRescaling.Fundamental
import Continuation.SignatureJointTransport.Frame

/-! Smooth endpoint frames for the original alternating radial transport. -/
noncomputable section
open Bundle Manifold Set Function Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The actual alternating transport has a jointly smooth endpoint frame and inverse frame.
Its restrictions to radial segments in the common domain are actual parallel fields.
Agreement with the unchanged chosen radial section is imposed only on its genuine fixed-center
radial domain, without asserting any regularity of the chosen fixed-center radii. -/
theorem exists_joint_radial_alternating_parallel_frame (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let b : E × E → M := fun p => expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) p.2)
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      (∀ p ∈ Ω, p.1 ∈ κ.target ∧ κ.symm p.1 ∈ e.baseSet ∧
        κ.symm p.1 ∈ f.baseSet ∧ b p ∈ f.baseSet ∧
        e.symmL ℝ (κ.symm p.1) p.2 ∈ expDomain g (κ.symm p.1)) ∧
      ∃ T : ∀ p, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I (b p) [⋀^Fin k]→L[ℝ] ℝ),
        ContMDiffOn 𝓘(ℝ, (E × E) × (E [⋀^Fin k]→L[ℝ] ℝ))
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun q => (⟨b q.1, T q.1 q.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (Ω ×ˢ univ) ∧
        ContDiffOn ℝ ∞
          (fun q : (E × E) × (E [⋀^Fin k]→L[ℝ] ℝ) =>
            (T q.1).symm (f.symmL ℝ (b q.1) q.2)) (Ω ×ˢ univ) ∧
        (∀ p ∈ Ω, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
          ‖(e.symmL ℝ (κ.symm p.1) p.2 : E)‖ < radialRadius (I := I) g (κ.symm p.1) →
          T p a = radialTransportAlternatingSection g (κ.symm p.1)
            (f.symmL ℝ (κ.symm p.1) a) (b p)) ∧
        (∀ u : E, (u, 0) ∈ Ω → ∀ᶠ v : E in 𝓝 0,
          (u, v) ∈ Ω ∧ ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
            T (u, v) a = radialTransportAlternatingSection g (κ.symm u)
              (f.symmL ℝ (κ.symm u) a) (b (u, v))) ∧
        ∀ p ∈ Ω, (∀ t ∈ Icc (0 : ℝ) 1, (p.1, t • p.2) ∈ Ω) →
          ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
            MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
              (fun t : ℝ => (⟨b (p.1, t • p.2), T (p.1, t • p.2) a⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (Icc 0 1) ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              ((LeviCivita g).alternating k).derivAlongWithin
                (fun s : ℝ => b (p.1, s • p.2)) (fun s => T (p.1, s • p.2) a)
                (Icc 0 1) t = 0 := by
  dsimp only
  let κ := extChartAt I c
  let b : E × E → M := fun p => expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) p.2)
  obtain ⟨Ω, hΩ, hcΩ, hbase, hzero, hγ, hcover, Φ, hΦ, -, hinv, hinvs,
    hlift, hpar, hagree, hscale⟩ :=
    exists_joint_radial_alternating_fundamental_rescaling g e k f hc hcf
  have ht : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have ht' : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 := Ioo_subset_Icc_self ht
  have hb : ContMDiffOn 𝓘(ℝ, E × E) I ∞ b Ω := by
    simpa only [Function.comp_def, Function.uncurry, id_eq, one_smul] using hγ.comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn (fun _ hp => ⟨hp, ht⟩)
  have hbf (p : E × E) (hp : p ∈ Ω) : b p ∈ f.baseSet := by
    simpa only [one_smul] using (hcover p hp 1 ht').1
  have hpf (p : E × E) (hp : p ∈ Ω) : κ.symm p.1 ∈ f.baseSet := by
    have h := (hcover p hp 0 (by constructor <;> norm_num)).1
    rwa [hzero] at h
  have hΦ₁ : ContMDiffOn 𝓘(ℝ, E × E)
      𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun p => Φ p 1) Ω :=
    (hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hp => ⟨hp, ht⟩)).contMDiffOn
  obtain ⟨T, heq, -, -⟩ := f.exists_contMDiffOn_linearFrame hb
    (fun p hp => hbf p hp) hΦ₁ (fun p hp => hinv p hp 1 ht)
  have hEq : ∀ p ∈ Ω, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
      ‖(e.symmL ℝ (κ.symm p.1) p.2 : E)‖ < radialRadius (I := I) g (κ.symm p.1) →
      T p a = radialTransportAlternatingSection g (κ.symm p.1)
        (f.symmL ℝ (κ.symm p.1) a) (b p) := by
    intro p hp a hv
    rw [heq p hp]
    have h := hagree p hp (f.symmL ℝ (κ.symm p.1) a) hv 1
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    rw [f.continuousLinearMapAt_symmL (hpf p hp)] at h
    dsimp only at h
    erw [one_smul] at h
    exact h
  refine ⟨Ω, hΩ, hcΩ, ?_, T, ?_, ?_, hEq, ?_, ?_⟩
  · intro p hp
    refine ⟨(hbase p hp).1, (hbase p hp).2, hpf p hp, hbf p hp, ?_⟩
    simpa only [one_smul] using (hcover p hp 1 ht').2
  · have harg : ContDiff ℝ ∞
        (fun q : (E × E) × (E [⋀^Fin k]→L[ℝ] ℝ) => ((q.1, (1 : ℝ)), q.2)) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    have h := hlift.comp (harg.contMDiff.contMDiffOn (s := Ω ×ˢ univ))
      (fun _ hq => ⟨⟨hq.1, ht⟩, hq.2⟩)
    dsimp only [Function.comp_def] at h
    apply h.congr
    intro q hq
    have hx : b q.1 = expMap g (κ.symm q.1.1)
        (e.symmL ℝ (κ.symm q.1.1) ((1 : ℝ) • q.1.2)) := by
      rw [one_smul]
    calc
      _ = (⟨b q.1, f.symmL ℝ (b q.1) (Φ q.1 1 q.2)⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) := by
        exact congrArg (fun a : TangentSpace I (b q.1) [⋀^Fin k]→L[ℝ] ℝ =>
          (⟨b q.1, a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (heq q.1 hq.1 q.2)
      _ = _ := congrArg (fun y : M => (⟨y, f.symmL ℝ y (Φ q.1 1 q.2)⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) hx
  · have hA := hinvs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hp => ⟨hp, ht⟩)
    have h := (hA.comp (contDiff_fst.contDiffOn (s := Ω ×ˢ univ)) (fun _ hq => hq.1)).clm_apply
      contDiff_snd.contDiffOn
    dsimp only [Function.comp_def, id_eq] at h
    apply h.congr
    intro q hq
    apply (T q.1).injective
    rw [(T q.1).apply_symm_apply, heq q.1 hq.1,
      (hinv q.1 hq.1 1 ht).self_apply_inverse]
  · intro u hu
    have hn : Continuous (fun v : E => ‖(e.symmL ℝ (κ.symm u) v : E)‖) := by
      change Continuous (fun v : E =>
        ‖tangentSpaceModelContinuousLinearEquiv (I := I) (κ.symm u)
          (e.symmL ℝ (κ.symm u) v)‖)
      exact ((tangentSpaceModelContinuousLinearEquiv (I := I) (κ.symm u)).continuous.comp
        (e.symmL ℝ (κ.symm u)).continuous).norm
    have hsmall : ∀ᶠ v : E in 𝓝 0,
        ‖(e.symmL ℝ (κ.symm u) v : E)‖ < radialRadius (I := I) g (κ.symm u) :=
      hn.continuousAt.eventually_lt continuousAt_const (by
        rw [map_zero]
        change ‖(0 : E)‖ < radialRadius g (κ.symm u)
        rw [norm_zero]
        exact radialRadius_pos g (κ.symm u))
    have hnear : ∀ᶠ v : E in 𝓝 0, (u, v) ∈ Ω :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hu)
    filter_upwards [hnear, hsmall] with v hv hs
    exact ⟨hv, fun a => hEq (u, v) hv a hs⟩
  · intro p hp hsegment a
    have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have heqScaled (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        T (p.1, t • p.2) a = f.symmL ℝ (b (p.1, t • p.2)) (Φ p t a) := by
      rw [heq _ (hsegment t ht), hscale p hp t ht (hsegment t ht) 1
        (right_mem_Icc.mpr zero_le_one), mul_one]
    have hdiff : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨b (p.1, t • p.2), f.symmL ℝ (b (p.1, t • p.2)) (Φ p t a)⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (Ioo (-1 : ℝ) 2) :=
      (hlift.comp
        ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contMDiff.contMDiffOn
        (fun _ hs => ⟨⟨hp, hs⟩, mem_univ a⟩)).mdifferentiableOn (by simp)
    refine ⟨(hdiff.mono hsub).congr (fun t ht => ?_), ?_⟩
    · exact congrArg (fun v : TangentSpace I (b (p.1, t • p.2)) [⋀^Fin k]→L[ℝ] ℝ =>
        (⟨b (p.1, t • p.2), v⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) (heqScaled t ht)
    · intro t ht
      rw [((LeviCivita g).alternating k).derivAlongWithin_congr heqScaled (heqScaled t ht)]
      exact ((LeviCivita g).alternating k).derivAlongWithin_eq_zero_mono
        (hdiff t (hsub ht)) hsub (hpar p hp a t (hsub ht))

end DifferentialGeometry.Geometry.Riemannian.Variation
