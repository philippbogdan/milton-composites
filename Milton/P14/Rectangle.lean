import Milton.P14.Block
import Milton.P14.Moment
import Milton.P14.Extreme
import Milton.P14.Materials

/-!
The uniform-moment theorem and the exact reduction of the two singular
answers to the full physical result in Problem 8.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.P8

theorem uniform_test : UniformTest := by
  intro d hd p D T f κ μ x y hk hm hT hR
  constructor
  · rintro ⟨ht,R,M,hr,hM,h⟩
    have he := root_unique hr hR
    subst R
    exact ⟨ht,block_uniform hd p hk hm hT hM h⟩
  · rintro ⟨ht,h⟩
    exact ⟨ht,_,_,hR,uniformMoment_mem hd p hk hm,h⟩

theorem extreme_of_p8 (h8 : Milton.P8.Answer) : Extreme :=
  extreme_of_uniform h8 uniform_test

theorem answer_of_p8 (h8 : Milton.P8.Answer) : Answer :=
  ⟨finite, extreme_of_p8 h8⟩

end Milton.P14
