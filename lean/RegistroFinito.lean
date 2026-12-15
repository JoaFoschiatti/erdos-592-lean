import Pistas

/-!
# De las seis lecturas de alturas a un tipo que cubre la pareja
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

def elegido (x y : Forma) (i j : Actor) := if i<j then x else y

structure Material (D : ℕ) (x y : Forma) (s : Diario) : Prop where
  inicio : Concuerda Prefijos.inicial s
  cambia : cambios s
  cota : Reflejo.Rango s
  gasto : dobles (anotar s) ≤ D
  lee : ∀ i j : Actor, i≠j →
    coincide guia3 (elegido x y i j) (medidas i (observar i j s)).dropLast

def reloj (D : ℕ) := 2*D+10
def ancho (L : ℕ) := 4*L+1

variable {D L n : ℕ} {x y : Forma} {s : Diario} {t : Partes} {i : Actor}

theorem Material.segmenta (u : Material D x y s) :
    ∃ t, concatenar t=anotar s ∧ total Prefijos.inicial (concatenar t) ∧ t.length≤reloj D := by
  have g := recorrer u.inicio u.cambia
  obtain ⟨t,k,l⟩ := dividir g.1 (alternancias u.cambia)
  refine ⟨t,k,by rwa [k],?_⟩
  have num : finales (anotar s)=3 := by
    rw [suma_finales,vivos,← u.inicio.1,← u.inicio.1,← u.inicio.1]
    rfl
  have poca : inicioSimple (anotar s) ≤ 1 := by
    cases anotar s with
    | nil => exact Nat.zero_le _
    | cons x v => rw [inicioSimple];by_cases l : privada x <;> simp [l]
  have le := u.gasto
  unfold reloj
  unfold cortes at l
  omega

theorem Material.actor (u : Material D x y s) (h : concatenar t=anotar s)
    (v : total Prefijos.inicial (concatenar t)) (z : t.length≤L) (i : Actor) :
    ∃ p e, Local i p e L ∧
      ∀ j, i≠j → coincide guia3 (elegido x y i j) (alturas j p) ∧
         fotos j p ++ [e.2]=lista i j 0 t := by
  obtain ⟨q,aq⟩ := asignar i ((sellos_sin_tiempo 0 t).trans h)
  have act : tiene i s=true := (u.inicio.1 i).symm
  obtain ⟨p,e,rfl,fin,prev⟩ := aq.ultima act
  refine ⟨p,e,local_de_diario aq z u.cota v.1 fin prev,?_⟩
  intro j ne
  constructor
  · rw [← quita_fin j fin prev,aq.medida ne]
    exact u.lee i j ne
  rw [← quita_entrega j fin prev,aq.fechada,pareja_lista ne]

theorem Material.actores (u : Material D x y s) (h : concatenar t=anotar s)
    (v : total Prefijos.inicial (concatenar t)) (z : t.length≤L)
    (big : 2*L≤n) (nz : 0<n) (i : Actor) :
    ∃ (f : Letra L) (m : Actor → Molde L n),
      f.val.evento.actor=i ∧ f.val.evento.finaliza=true ∧
      sirven L n i (izq i) (der i) (m (izq i)) (m (der i)) ∧
      ∀ j, i≠j → (∀ r ∈ banda L n (m j), r.tiempo<f.val.tiempo) ∧
        ∃ l, dibuja L n (m j) (elegido x y i j) l ∧ l++[f.val]=lista i j 0 t := by
  obtain ⟨p,e,k,g⟩ := u.actor h v z i
  obtain ⟨j1,j2,j3⟩ := vecinos i
  obtain ⟨l,r,d,z1,z2,sub1,sub2⟩ := dos_descripciones big nz k.serie k.interno
    (g _ j1).1 (g _ j2).1
  let m := fun j => if j=izq i then l else r
  have iz : m (izq i)=l := ite_eq_left rfl
  have de : m (der i)=r := ite_eq_right j3.symm
  have f (j : Actor) (s : Senal) (hs : s ∈ huella j p) : s.tiempo<e.2.tiempo := by
    obtain ⟨⟨_,u⟩,_⟩ := fotos_mem.mp hs
    exact k.despues _ u
  refine ⟨⟨e.2,k.corto⟩,m,k.actor,k.fin,by rwa [iz,de],?_⟩
  intro j ne
  rcases alternativas i j ne with rfl|rfl
  · rw [iz]
    exact ⟨fun _ a => f _ _ (sub1 a),_,z1,(g _ j1).2⟩
  rw [de]
  exact ⟨fun _ a => f _ _ (sub2 a),_,z2,(g _ j2).2⟩

theorem Material.admite (u : Material D x y s) :
    ∃ r : Tipo (reloj D) (ancho (reloj D)), r.admite x y := by
  obtain ⟨t,h,v,le⟩ := u.segmenta
  choose f m a b c g using u.actores h v le (n:=ancho (reloj D))
    (by unfold ancho;omega) (by unfold ancho;omega)
  let r : Tipo (reloj D) (ancho (reloj D)) := {
    codigo := ⟨guia Prefijos.inicial t,by rwa [longitud_guia]⟩
    fin := f, moldes := m, autor := a, termina := b, coincide := c
    previo := fun i j ne => (g i j ne).1 }
  exact ⟨r,t,v,rfl,fun i j ne => (g i j ne).2⟩

theorem suficiente (h : ∀ x y : Forma, cantidad (hojas x) (hojas y) →
    ∃ s, Material D x y s) : CubreFormas (reloj D) (ancho (reloj D)) := by
  intro x y c
  obtain ⟨_,u⟩ := h x y c
  exact u.admite

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.suficiente
