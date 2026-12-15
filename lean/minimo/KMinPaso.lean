import KMinInicio

/-!
# Autómata de una sola pareja

El índice c = 2k + p guarda el número k de tramos ya cerrados y el bit p
que indica que el máximo pendiente se alcanzó. Hay cuatro modos m,
según se cierre el tramo y según se consuma una unidad adicional.
-/
namespace Particion592.Reflejo.Minimo

variable {x y z : Actor} {s t : Diario} {k h c u r : Nat} {W : List Nat}

def cierra (m : Nat) := m/2
def avance (m : Nat) := cierra m + m%2

def permiso (W : List Nat) (x y z : Actor) (h m c : Nat) : Bool :=
  let k := c/2
  let p := c%2
  let r := W[k]?.getD 0
  k < W.length && turno x y k == z && h ≤ r &&
    if cierra m = 0 then
      m == (if p=0 ∧ r≤h then 1 else 0)
    else
      (r == 4 || p == 1 || r == h) && m == 3-p

theorem turno_sigue
    (p : ∀ i (hi : i < ((z,r)::t).length), ((z,r)::t)[i].1=turno x y (k+i)) :
    ∀ i (hi : i<t.length), t[i].1=turno x y (k+1+i) := by
  intro i hi
  simpa [Nat.add_assoc,Nat.add_comm 1] using p (i+1) (Nat.succ_lt_succ hi)

theorem da_altura (e : ((z,r)::t).map Prod.snd = W.drop k) :
    k < W.length ∧ W[k]?.getD 0 = r ∧ t.map Prod.snd = W.drop (k+1) := by
  have p := congrArg List.length e
  simp at p
  have le : k < W.length := by omega
  rw [List.drop_eq_getElem_cons le,List.map_cons] at e
  have g := List.cons.inj e
  exact ⟨le, by simpa [le] using g.1.symm,g.2⟩

private theorem mantener {p : Nat} (e : p=credito u r) (hi : 0<h) :
    let m := if p=0 ∧ r ≤ h then 1 else 0
    m < 4 ∧ cierra m=0 ∧ p + avance m = credito (max u h) r := by
  subst p
  unfold avance cierra credito
  dsimp only
  split <;> split <;> split <;> omega

private theorem cerrar (hi : 0<h) (e : r=4 ∨ max u h=r) :
    let p := credito u r
    let m := 3-p
    m<4 ∧ cierra m=1 ∧ (r=4 ∨ p=1 ∨ r=h) ∧ p + avance m=2 := by
  unfold avance cierra credito
  dsimp only
  split <;> omega

theorem pasar (g : Cuenta W x y ((z,h)::s) k c) (e : z=x ∨ z=y)
    (hi : 0<h) (hs : h≤3) :
    ∃ m : Nat, m<4 ∧ permiso W x y z h m c ∧
      Cuenta W x y s (k+cierra m) (c+avance m) ∧
      (cierra m=0 → ∃ j q, observar x y s=(z,j)::q) := by
  obtain ⟨le,u,l,rfl,a,b,d⟩ := g
  have o : observar x y ((z,h)::s) = (z,h)::(observar x y s) := by
    simp [observar,e]
  rw [o] at a
  obtain ⟨r,t,eq⟩ : ∃ r t, l=(z,r)::t := by cases a <;> exact ⟨_,_,rfl⟩
  subst l
  have j := acotada a hs
  have w : turno x y k = z := (d 0 (by simp)).symm
  obtain ⟨bound,he,hb⟩ := da_altura b
  unfold indice
  rw [he]
  have hw : W[k] = r := by simpa [bound] using he
  have bit : credito u r ≤ 1 := by unfold credito;split <;> omega
  have par : (2*k+credito u r)%2=credito u r := by omega
  have div : (2*k+credito u r)/2=k := by omega
  cases a with
  | sigue q g =>
    let m := if credito u r=0 ∧ r≤h then 1 else 0
    obtain ⟨b4,ci,av⟩ : m<4 ∧ cierra m=0 ∧ credito u r+avance m=credito (max u h) r :=
      mantener rfl hi
    refine ⟨m,b4,?_,?_,fun _ => (espera g).2⟩
    · simp [permiso,div,par,bound,w,j,hw,ci,m]
    · rw [ci,Nat.add_zero,Nat.add_assoc,av]
      exact ⟨le,_,_,by simp [indice,he],g,b,d⟩
  | cierra fin g =>
    let m := 3-credito u r
    obtain ⟨b4,ci,con,av⟩ :
        m<4 ∧ cierra m=1 ∧ (r=4 ∨ credito u r=1 ∨ r=h) ∧ credito u r+avance m=2 :=
      cerrar hi fin
    refine ⟨m,b4,?_,?_,by omega⟩
    · simp [permiso,div,par,bound,w,j,hw,ci,m,or_assoc,con]
    · rw [ci,Nat.add_assoc,av]
      exact ⟨bound,0,t,by simp [indice,credito,Nat.mul_add],g,hb,turno_sigue d⟩

end Particion592.Reflejo.Minimo
#print axioms Particion592.Reflejo.Minimo.pasar
