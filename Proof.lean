-- The early switch and the no-gap overlap in the longest-connector proof.
theorem excludedOnce (r e f : Int) (a : Int) (gap : f-e ≥ 6*r) (rp : 0<r)
    (left : -10*r ≤ a-4*e) (right : a-4*e ≤ 10*r) :
    a-4*f < -10*r := by omega

theorem rungOdd (e i : Int)  :
    (e-2*i)+(e-2*i+1)=4*(e/2-i)+1 ∨ e%2=1 := by omega

theorem lateRange (m c : Int) (lo : 5≤c) (hi : c≤4*m-3) (odd : c%2=1) :
    ∃ i j : Int, 0≤i ∧ i≤m-2 ∧ 0≤j ∧ j≤m-2 ∧ c=5+2*(i+j) := by
  refine ⟨min (m-2) ((c-5)/2), (c-5)/2-min (m-2) ((c-5)/2), ?_⟩
  omega
#print axioms excludedOnce
#print axioms rungOdd
#print axioms lateRange

theorem earlyRange (E c : Int) (size : 4 ≤ E) (even : E%2=0)
    (lo : 5 ≤ c) (hi : c ≤ 4*E-3) (odd : c%2=1) :
    ∃ i j : Int, 0≤i ∧ i≤E-2 ∧ i%2=0 ∧ 0≤j ∧ j≤E-2 ∧ c=5+2*(i+j) := by
  let s := (c-5)/2
  let i := min (E-2) (2*(s/2))
  exact ⟨i,s-i,by unfold i s; omega⟩

theorem switchSums (a b q : Int) :
    (a+(b+3*q)=(a+q)+(b+2*q)) ∧
    ((a+q)+(b+4*q)=(a+2*q)+(b+3*q)) ∧
    ((a+2*q)+(b+2*q)=a+(b+4*q)) := by omega
#print axioms earlyRange
#print axioms switchSums
