import Agrupar

/-!
# Del registro físico local a las dos descripciones finitas

Se reúnen por inducción las marcas de un vértice, sin imponer cotas
sobre el número de hijos. Al terminar cada nivel se dispone de una
casilla libre por cada posición no utilizada del alfabeto.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo

variable {G M : Type} {L d n : ℕ} {D : G → Adorno M}
  {Z : G → Banda} {C : Compatible G} {a b i : Actor} {f : Guion M}
  {p : Pista} {x y : Option (Grupo M)}

theorem un_nivel (z : Entre d f) (un : Uniforme L f D Z)
    (des : Describe d L f D Z C) (tope : 2*L≤n)
    (h : Serie i a b L p) (t : Interno (d+1) p)
    (u : coincide (escalones d f) x (alturas a p))
    (v : coincide (escalones d f) y (alturas b p)) :
    ∃ l r : Pauta G n, Reune D Z C i a b p (desplegar x) (desplegar y) l.val r.val := by
  obtain ⟨k,g⟩ := cortar z t ((coincide_tiras _ _).mp u) ((coincide_tiras _ _).mp v)
  obtain ⟨rfl,eq1,eq2,ok⟩ := de_cortes g
  obtain ⟨l,t,r,le⟩ := acotadas un des h ok 0 (fun _ _ => Nat.zero_le _)
  rw [eq1,eq2]
  exact r.completar (le.trans tope)

theorem Describe.subir (des : Describe d L f D Z C)
    (z : Entre d f) (un : Uniforme L f D Z) (tope : 2*L≤n) :
    Describe (d+1) L (escalones d f) (lee_grupo D) (zonas Z n) (se_juntan Z C n) := by
  intro i a b p x y _ h g u v
  obtain ⟨l,r,e⟩ := un_nivel z un des tope h g u v
  refine ⟨l,r,?_,?_,fun _ _ => e.juntas⟩
  · rintro m rfl
    exact ⟨e.primera,e.izq⟩
  rintro m rfl
  exact ⟨e.segunda,e.der⟩

def guia0 : Guion Forma0 := fun _ => []
def guia1 : Guion Forma1 := escalones 1 guia0
def guia2 : Guion Forma2 := escalones 2 guia1
def guia3 : Guion Forma3 := escalones 3 guia2

theorem entre0 : Entre 1 guia0 := by simp [Entre,guia0]
theorem entre1 : Entre 2 guia1 := entre0.piso (by decide)
theorem entre2 : Entre 3 guia2 := entre1.piso (by decide)
theorem entre3 : Entre 4 guia3 := entre2.piso (by decide)

theorem dos_descripciones {x y : Forma} (tope : 2*L≤n) (nz : 0<n)
    (h : Serie i a b L p) (t : Interno 4 p)
    (u : coincide guia3 x (alturas a p)) (v : coincide guia3 y (alturas b p)) :
    ∃ l r : Molde L n, sirven L n i a b l r ∧
      dibuja L n l x (fotos a p) ∧ dibuja L n r y (fotos b p) ∧
      banda L n l ⊆ huella a p ∧ banda L n r ⊆ huella b p := by
  have u0 := uniforme_inicial L
  have u1 := u0.subir 1 nz
  have u2 := u1.subir 2 nz
  have t1 := (describe_hoja L).subir entre0 u0 tope
  have t2 := t1.subir entre1 u1 tope
  obtain ⟨l,r,e⟩ := un_nivel entre2 u2 t2 tope h t u v
  exact ⟨l,r,e.juntas,e.primera,e.segunda,e.izq,e.der⟩

theorem cuenta_alturas {g : M → ℕ} (h : ∀ m, (f m).length+1=g m) (l : List M) (d : ℕ) :
    (tiras d f l).length = peso_lista g l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [tiras_cons,List.length_cons,List.length_append,ih]
    change _ = g m + peso_lista g l
    rw [← h m];omega

theorem cuenta_escalones {g : M → ℕ} (h : ∀ m, (f m).length+1=g m) (d : ℕ) (s : Grupo M) :
    (escalones d f s).length+1=peso_grupo g s := by
  have t := cuenta_alturas h s.val d
  rwa [tiras_cabeza,List.length_cons] at t

theorem largo3 (s : Forma3) : (guia3 s).length+1=hojas (some s) :=
  cuenta_escalones (f:=guia2) (g:=peso_grupo (peso_grupo (fun _ : Unit => 1)))
    (cuenta_escalones (f:=guia1) (g:=peso_grupo (fun _ : Unit => 1))
      (cuenta_escalones (f:=guia0) (g:=fun _ => 1) (fun _ => rfl) 1) 2) 3 s

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.dos_descripciones
#print axioms Particion592.Interaccion.Arboles.largo3
