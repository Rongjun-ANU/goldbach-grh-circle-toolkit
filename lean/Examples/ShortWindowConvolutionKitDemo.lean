/-
Copyright (c) 2026 Rongjun-ANU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ShortWindowConvolutionKit

open scoped BigOperators
open GoldbachCircleToolkit.CyclicSpectralTail GoldbachCircleToolkit.ShortWindowConvolution

namespace GoldbachCircleToolkitExamples

/-- Eight cells with a common Fourier bound give energy at most
`16 * B ^ 2` times the coefficient energy of the second signal. -/
theorem shortWindowConvolutionDemo (f g : ZMod 257 → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hFourier : ∀ j ∈ Finset.range 8, ∀ t : ZMod 257,
      ‖ZMod.dft (restrictSignal (shortSummandCell 127 16 j) (truncateSignal 127 f)) t‖ ≤ B) :
    (∑ n ∈ (Finset.Ico 64 80).image (fun n : ℕ => (n : ZMod 257)),
        Complex.normSq (cyclicConvolution (truncateSignal 127 f) g n)) ≤
      16 * B ^ 2 * ∑ n : ZMod 257, Complex.normSq (g n) := by
  have h := short_window_convolution_energy_le (q := 257) (b := 64) (w := 16) (L := 127)
    (by decide) (by decide) (by decide) (Finset.Ico 64 80) (by decide)
    f g (fun _ => B) (fun _ _ => hB) hFourier
  change _ ≤ (∑ _ ∈ Finset.range 8, B ^ 2) *
    (2 * ∑ n : ZMod 257, Complex.normSq (g n)) at h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  convert h using 1
  ring

end GoldbachCircleToolkitExamples
