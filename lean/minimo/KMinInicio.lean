import LecturaFisica

/-!
# Lectura desde la definición por reducciones

Para una cota inferior hay que capturar todo registro admisible, incluidas
las reducciones que fusionan los factores sin seguir un orden prefijado.
-/
namespace Particion592.Reflejo.Minimo

abbrev Rango (s : Diario) := ∀ a ∈ s, 1 ≤ a.2 ∧ a.2 ≤ 3

variable {x y z : Actor} {s t l : Diario} {u h r : Nat}

private theorem separar (p : Diario) {a b : Nat} (pos : 0<a) (pos' : 0<b)
    (q : LeePar u (p ++ (x,max a b)::s) t) :
    LeePar u (p ++ (x,a)::(x,b)::s) t := by
  induction p generalizing t u with
  | nil =>
    cases q with
    | sigue e k =>
      rw [← Nat.max_assoc] at k
      exact .sigue pos (.sigue (by omega) k)
    | cierra e k =>
      rw [← Nat.max_assoc] at e
      exact .sigue pos (.cierra e k)
  | cons v p ih =>
    cases q with
    | sigue e k => exact .sigue e (ih k)
    | cierra e k => exact .cierra e (ih k)

theorem leer (g : Reduce s l) (v : Representa l t) (m : Rango s) : LeePar 0 s t := by
  induction g generalizing t with
  | quieto =>
    clear m
    induction v with
    | fin => exact .fin
    | paso k _ ih => exact .cierra (by simpa using k) ih
  | unir p x a b s _ ih =>
    have ha : 1 ≤ a ∧ a ≤ 3 := m (x,a) (by simp)
    have hb : 1 ≤ b ∧ b ≤ 3 := m (x,b) (by simp)
    apply separar p ha.1 hb.1
    apply ih v
    intro w hw
    rcases List.mem_append.mp hw with hp|ht
    · exact m _ (List.mem_append_left _ hp)
    rcases List.mem_cons.mp ht with rfl|hs
    · change 1 ≤ max a b ∧ max a b ≤ 3
      omega
    exact m _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))

theorem espera (g : LeePar u s ((x,r)::t)) :
    (r=4 ∨ u ≤ r) ∧ ∃ k l, s=(x,k)::l := by
  generalize eq : (x,r)::t = v at g
  induction g generalizing t with
  | fin => cases eq
  | @sigue a u h k s q _ _ ih =>
    cases eq
    exact ⟨(ih rfl).1.imp_right (fun m => by omega),_,_,rfl⟩
  | cierra e _ =>
    cases eq
    exact ⟨e.imp_right (fun m => by omega),_,_,rfl⟩

theorem acotada (g : LeePar u ((x,h)::s) ((x,r)::t)) (tope : h≤3) : h ≤ r := by
  cases g with
  | sigue _ k => have := (espera k).1; omega
  | cierra e _ => omega

def turno (x y : Actor) (i : Nat) : Actor := if i%2=0 then x else y

def credito (u r : Nat) := if 0<u ∧ r≤u then 1 else 0

def indice (W : List Nat) (k u : Nat) :=
  2*k + credito u (W[k]?.getD 0)

structure Cuenta (W : List Nat) (x y : Actor) (s : Diario) (k c : Nat) : Prop where
  cota : k ≤ W.length
  ve : ∃ u t, c=indice W k u ∧ LeePar u (observar x y s) t ∧
       t.map Prod.snd=W.drop k ∧
       ∀ i (hi : i<t.length), t[i].1=turno x y (k+i)

variable {W w : List Nat} {k c : Nat}

theorem al_inicio (g : vista x y w s) (m : Rango s) :
    Cuenta ([4,4]++w++[4,4]) x y s 0 0 := by
  obtain ⟨l,t,a,b,e,f⟩ := g
  have hm : Rango (observar x y s) := fun v hv => m _ (List.mem_filter.mp hv).1
  exact ⟨Nat.zero_le _,0,t,rfl,leer a b hm,f,fun i hi => by simpa [turno] using e i hi⟩

theorem Cuenta.limite (g : Cuenta W x y s k c) : c≤2*W.length := by
  obtain ⟨h,u,t,rfl,p,e,_⟩ := g
  unfold indice credito
  by_cases a : k=W.length
  · simp [a] at e
    subst t
    generalize observar x y s = v at p
    cases p
    simp [a]
  split <;> omega

theorem al_final (g : Cuenta W x y [] k c) : k=W.length ∧ c=2*W.length := by
  obtain ⟨h,u,t,rfl,p,e,_⟩ := g
  cases p
  have eq := congrArg List.length e
  simp at eq
  have z : k=W.length := by omega
  exact ⟨z,by simp [indice,credito,z]⟩

theorem otra (g : Cuenta W x y ((z,h)::s) k c) (e : z≠x) (f : z≠y) :
    Cuenta W x y s k c := by
  obtain ⟨a,u,t,rfl,p,k,m⟩ := g
  refine ⟨a,u,t,rfl,?_,k,m⟩
  simpa [observar,e,f] using p

end Particion592.Reflejo.Minimo
