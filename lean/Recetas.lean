import LectorNumerico

/-!
# De las ternas del certificado a las instrucciones de un perfil

Se añade la fase que acaba en B con cotas libres. «fin» es la
terminación de A. La corrección del verificador no requiere confiar
en la transformación del texto a las ternas. Se verifican el coste
y los lenguajes del perfil que efectivamente se obtiene.
-/
namespace Particion592.Verificador
open Reflejo

def alturaTexto (z : Char) := z.toNat-'0'.toNat

def formar : List Char → Actor → Actor → Receta
  | d::u::v::l,a,b =>
    let c : Actor := ⟨(3-a.val-b.val)%3,Nat.mod_lt _ (by decide)⟩
    let h := d.toNat < 'a'.toNat
    let i := d.toNat - (if h then 'A'.toNat else 'a'.toNat)
    let valor := fun j => if j=min a.val b.val then alturaTexto u else if j=max a.val b.val then alturaTexto v else 4
    let p : Techos := ⟨valor 0,valor 1,valor 2⟩
    if i=a.val then .izq p (decide h) (formar l b c) else .der p (decide h) (formar l a c)
  | _,a,_ => if a=1 then .izq ⟨4,4,4⟩ false .fin else .der ⟨4,4,4⟩ false .fin

def receta (s : String) : Receta := formar s.toList 0 1

def orientada (s : String) : Bool × Receta :=
  match s.toList with
  | '~'::l => (true,formar l 0 1)
  | l => (false,formar l 0 1)

def Cubre (D : Nat) (w : Palabra) : Prop :=
  ∃ p : Reflejo.Perfil, p.valido ∧ p.numero ≤ D+3 ∧
    (Reflejo.tres p w ∨ Reflejo.tres p w.reverse)

theorem Cubre.girar {D : Nat} {w : Palabra} (h : Cubre D w.reverse) : Cubre D w := by
  obtain ⟨p,a,b,d⟩ := h
  rw [List.reverse_reverse] at d
  exact ⟨p,a,b,d.symm⟩

def verificarDirecta (D : Nat) (p : Receta) : Option AF :=
  if p.perfil.numero≤D+3 then (tresMaquinas p).bind Lecturas.inter else none

theorem directa_bien {p : Receta} {a : AF} {D : Nat} {w : Palabra}
    (h : verificarDirecta D p=some a) (v : Valida w) (e : acepta a w) : Cubre D w := by
  unfold verificarDirecta at h
  split at h
  · next u =>
    obtain ⟨_,b,c⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨p.perfil,p.correcta,u,.inl (inter_bien b c v e)⟩
  contradiction

end Particion592.Verificador
#print axioms Particion592.Verificador.directa_bien
