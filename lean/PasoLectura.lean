import Instrucciones

/-!
# La transición no determinista del lector

Una instrucción de espera examina la letra que sigue y permite que
la consuma la instrucción siguiente. En una fase activa se puede
continuar la alternancia o cerrar la fase, si se cumplen sus tests.
-/
namespace Particion592.Verificador
open Reflejo

@[inline] def falta (p : Techos) (d a : Actor) (u : Bool) (k : Nat) :=
  u && !(d==a && p.valor d ≤ k)

@[inline] def basta (p : Techos) (d : Actor) (u : Bool) := !u || p.valor d == 4

@[inline] def sigueActivo (l : Plan) (a b d o : Actor) (p : Techos) (g u v : Bool)
    (i : Actor) (k : Nat) : List Plan :=
  if i=a ∧ 0<k ∧ k≤4 ∧ (k=4 ∨ k≤p.valor a ∨ g=true) then
    let f := falta p d a u k
    let t := falta p o a v k
    let r := (Regla.activo b a d o p false f t)::l
    if a=d ∧ b=o ∧ basta p d f ∧ basta p o t then [r,l] else [r]
  else []

def leer : Plan → Actor → Nat → List Plan
  | [],_,_ => []
  | .final a::l,i,k => if i=a ∧ k=4 then [l] else []
  | .doble d c::l,i,k => if i=d ∧ (k=4 ∨ k=c) then [l] else []
  | .espera o c g::l,i,k =>
    if i=o ∧ c≤k ∧ (g=true → k=4 ∨ k=c) then leer l i k else []
  | .activo a b d o p g u v::l,i,k => sigueActivo l a b d o p g u v i k

variable {a b d o i : Actor} {p : Techos} {l t : Plan} {k : Nat} {s z : Diario}
  {g u v : Bool}

theorem agrega_altura (h : falta p d a u k=true → alcanza p.valor d z) (e : u=true) :
    alcanza p.valor d ((a,k)::z) := by
  by_cases c : d=a ∧ p.valor d≤k
  · obtain ⟨rfl,r⟩ := c
    exact .inr ⟨k,List.mem_cons_self,r⟩
  have m : falta p d a u k=true := by
    by_cases z : d=a
    · have n : ¬p.valor d≤k := fun u => c ⟨z,u⟩
      simp [falta,e,n]
    simp [falta,e,z]
  rcases h m with r|⟨j,hj,t⟩
  · exact .inl r
  exact .inr ⟨j,List.mem_cons_of_mem _ hj,t⟩

theorem basta_altura (h : basta p d (falta p d a u k)) (e : u=true) :
    alcanza p.valor d [(a,k)] := by
  apply agrega_altura _ e
  intro t
  have q : p.valor d=4 := by simpa [basta,t] using h
  exact .inl q

theorem observada (h : t ∈ sigueActivo l a b d o p g u v i k) (e : interpreta t s) :
    interpreta (.activo a b d o p g u v::l) ((i,k)::s) := by
  unfold sigueActivo at h
  split at h
  · next m =>
    obtain ⟨rfl,h1,h2,h3⟩ := m
    dsimp only at h
    have seguir (e : interpreta (.activo b i d o p false (falta p d i u k)
        (falta p o i v k)::l) s) :
        interpreta (.activo i b d o p g u v::l) ((i,k)::s) := by
      obtain ⟨z,r,rfl,solo,y,x,w,c⟩ := e
      exact ⟨(i,k)::z,r,rfl,.mas k solo,.paso h1 h2 h3 y,agrega_altura x,agrega_altura w,c⟩
    split at h
    · next f =>
      rcases List.mem_cons.mp h with rfl|m
      · exact seguir e
      obtain rfl := List.mem_singleton.mp m
      obtain ⟨rfl,rfl,a,b⟩ := f
      exact ⟨[(i,k)],s,rfl,.solo k,.paso h1 h2 h3 .nada,basta_altura a,basta_altura b,e⟩
    obtain rfl := List.mem_singleton.mp h
    exact seguir e
  contradiction

theorem leer_fiel (h : t ∈ leer l i k) (e : interpreta t s) :
    interpreta l ((i,k)::s) := by
  induction l with
  | nil => contradiction
  | cons r l ih =>
    cases r with
    | final a =>
      rw [leer] at h
      split at h
      · next z =>
        obtain rfl := List.mem_singleton.mp h
        obtain ⟨rfl,rfl⟩ := z
        exact ⟨s,rfl,e⟩
      contradiction
    | doble d c =>
      rw [leer] at h
      split at h
      · next z =>
        obtain rfl := List.mem_singleton.mp h
        obtain ⟨rfl,v⟩ := z
        exact ⟨k,s,rfl,v,e⟩
      contradiction
    | espera o c g =>
      rw [leer] at h
      split at h
      · next z =>
        obtain ⟨rfl,m,x⟩ := z
        exact ⟨k,s,rfl,m,x,ih h⟩
      contradiction
    | activo => exact observada h e

end Particion592.Verificador
#print axioms Particion592.Verificador.leer_fiel
