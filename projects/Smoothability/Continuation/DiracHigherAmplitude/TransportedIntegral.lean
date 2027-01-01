import Continuation.DiracBundleIntegral.NativeIntegral

/-! Smooth radial integration after pullback into an original spinor fiber. -/

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance transportSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance transportSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance transportSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance transportSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance transportSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance transportSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance transportSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance transportSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull a source into the original initial fiber, integrate there, and apply the same
forward map. All actions are jointly smooth on the same supplied radial domain. -/
theorem contMDiffOn_originalTransportedRadialIntegral
    (k : ℕ) {D : Set (M × E)} (hD : IsOpen D)
    (hstar : ∀ q ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, (q.1, r • q.2) ∈ D)
    {W : Set (M × M)} (Φ : M × E → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ Φ D)
    (hmap : ∀ q ∈ D, (q.1, Φ q) ∈ W)
    (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hA : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W})
    (hAi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : M × TotalSpace S s.spinorCore.Fiber =>
        (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1, z.2.proj) ∈ W})
    (hF : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W}) :
    let B (q : M × E) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1 :=
      (A (q.1, Φ q)).inverse.comp (F (q.1, Φ q))
    ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E =>
        (⟨Φ (z.1.proj, z.2), A (z.1.proj, Φ (z.1.proj, z.2))
          ((radialIntegral k (fun v => B (z.1.proj, v)) z.2 :
            s.spinorCore.Fiber z.1.proj →L[ℂ] s.spinorCore.Fiber z.1.proj) z.1.2)⟩ :
              TotalSpace S s.spinorCore.Fiber)) {z | (z.1.proj, z.2) ∈ D} := by
  dsimp only
  let U : Set (TotalSpace S s.spinorCore.Fiber × E) := {z | (z.1.proj, z.2) ∈ D}
  let B (q : M × E) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1 :=
    (A (q.1, Φ q)).inverse.comp (F (q.1, Φ q))
  have hbase : ContMDiff ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E)) I ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E => z.1.proj) :=
    (contMDiff_proj (F := S) s.spinorCore.Fiber).comp contMDiff_fst
  have hΦlift : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E)) I ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E => Φ (z.1.proj, z.2)) U :=
    hΦ.comp (hbase.prodMk contMDiff_snd).contMDiffOn (fun _ hz => hz)
  have hinput : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E))
      ((I.prod 𝓘(ℝ, S)).prod I) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E => (z.1, Φ (z.1.proj, z.2))) U :=
    contMDiffOn_fst.prodMk hΦlift
  have hsource : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E =>
        (⟨Φ (z.1.proj, z.2), F (z.1.proj, Φ (z.1.proj, z.2)) z.1.2⟩ :
          TotalSpace S s.spinorCore.Fiber)) U :=
    hF.comp hinput (fun z hz => hmap (z.1.proj, z.2) hz)
  have hpull : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E =>
        (⟨z.1.proj, B (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber)) U := by
    have hh := hAi.comp (hbase.contMDiffOn.prodMk hsource)
      (fun z hz => hmap (z.1.proj, z.2) hz)
    simpa only [B, ContinuousLinearMap.comp_apply] using! hh
  have hint := contMDiffOn_originalSpinorRadialIntegral s k hD hstar B hpull
  have hout := hA.comp (hint.prodMk hΦlift) (fun z hz => hmap (z.1.proj, z.2) hz)
  simpa only [B] using! hout

end Smoothability.SpinSpinCCompatibility
