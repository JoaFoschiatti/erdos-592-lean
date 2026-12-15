import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg36extra : Nat := tomaNumero% "datos/P5-36.extra"
noncomputable def pg36M : Mundo := presenta baseL 36 pg36extra

private noncomputable def pg36G : Grupo := tomaGrupo% "datos/P5-36.serie"
private theorem pg36Gf0 : pg36G.t.bien pg36M.n pg36M.w := by decide +kernel
private theorem pg36Gf1 : buscar pg36M pg36G.b pg36G.mascara pg36G.t.a pg36G.d.a pg36G.a := by decide +kernel
private theorem pg36Gf2 : buscar pg36M pg36G.b pg36G.mascara pg36G.t.b pg36G.d.b pg36G.l := by decide +kernel
private theorem pg36Gf3 : buscar pg36M pg36G.b pg36G.mascara pg36G.t.c pg36G.d.c pg36G.c := by decide +kernel
private theorem pg36Gf4 : enlaza pg36M pg36G.t pg36G.d 1 pg36G.u := by decide +kernel
private theorem pg36Gf5 : enlaza pg36M pg36G.t pg36G.d 2 pg36G.v := by decide +kernel
private theorem pg36Gf6 : enlaza pg36M pg36G.t pg36G.d 3 pg36G.w := by decide +kernel
private theorem reglaspg36G : Reglas pg36M pg36G :=
  ⟨pg36Gf0,pg36Gf1,pg36Gf2,pg36Gf3,pg36Gf4,pg36Gf5,pg36Gf6⟩

private noncomputable def pg36F : Placa := tomaPlaca% "datos/P5-36.placa"
private theorem pg36Ff0 : pg36F.normal := by decide +kernel
private theorem pg36Ff1 : sinLetras pg36F.n pg36F.nodos := by decide +kernel
private theorem pg36Ff2 : pg36F.giros := by decide +kernel
private theorem pg36Ff3 : seguidas pg36F.m pg36F.nodos pg36F.cola pg36F.reforzar := by decide +kernel
private theorem pg36Ff4 : presenteEn pg36F.n pg36F.nodos pg36F.pago pg36F.acierto := by decide +kernel
private theorem pg36Ff5 : presenteEn pg36F.n pg36F.nodos pg36F.falta pg36F.fallo := by decide +kernel
private theorem pg36Ff6 : buscar pg36M pg36G.b pg36G.mascara pg36F.idiomas pg36F.destinos pg36F.busqueda := by decide +kernel
private theorem pg36Ff7 : saltos pg36M pg36F.n pg36F.nodos pg36F.falta pg36F.idiomas pg36F.destinos := by decide +kernel
private theorem pg36Ff8 : bordes pg36M.n pg36F.n pg36G.t pg36F.nodos pg36F.pago pg36F.cola := by decide +kernel
private theorem pg36Ff9 : pg36F.publica := by decide +kernel
private theorem listapg36F : Lista pg36M pg36G pg36F :=
  ⟨pg36Ff0,pg36Ff1,pg36Ff2,pg36Ff3,pg36Ff4,pg36Ff5,pg36Ff6,pg36Ff7,pg36Ff8,pg36Ff9⟩

private noncomputable def pg36T : TablaProducto := tomaProducto% "datos/P5-36.prod"
private theorem pg36Tf0 : pg36M.w=28 := by decide +kernel
private theorem pg36Tf1 : acaba pg36M.n pg36T.t := by decide +kernel
private theorem pg36Tf2 : registro pg36M.m pg36T.inicio.cant pg36T.t pg36T.inicio.datos := by decide +kernel
private theorem pg36Tf3 : indica pg36M.m pg36T.lista pg36T.inicio.control := by decide +kernel
private theorem pg36Tf4 : carga pg36M.m pg36T.lista pg36T.t pg36T.v pg36T.completar := by decide +kernel
private theorem pg36Tf5 : buscar pg36M pg36T.b pg36T.mascara pg36T.t.a pg36T.d.x pg36T.da := by decide +kernel
private theorem pg36Tf6 : buscar pg36M pg36T.b pg36T.mascara pg36T.t.b pg36T.d.y pg36T.db := by decide +kernel
private theorem pg36Tf7 : enLetra pg36M pg36T.t pg36T.d 1 pg36T.uno := by decide +kernel
private theorem pg36Tf8 : enLetra pg36M pg36T.t pg36T.d 2 pg36T.dos := by decide +kernel
private theorem pg36Tf9 : enLetra pg36M pg36T.t pg36T.d 3 pg36T.tres := by decide +kernel
private theorem pg36Tf10 : porTres pg36M pg36T.t pg36T.v pg36T.d pg36T.separador := by decide +kernel
private theorem prodpg36T : Probada pg36M pg36T :=
  ⟨pg36Tf0,pg36Tf1,pg36Tf2,pg36Tf3,pg36Tf4,pg36Tf5,pg36Tf6,pg36Tf7,pg36Tf8,pg36Tf9,pg36Tf10⟩

private noncomputable def pg36Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-36-0.ped"
private theorem okpg36Y0 : pg36Y0.todas
    (Testigo.ver columnas pg36F.carta pg36T.inicio sinGiros) := by decide +kernel

private noncomputable def pg36Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-36-1.ped"
private theorem okpg36Y1 : pg36Y1.todas
    (Testigo.ver columnas pg36F.carta pg36T.inicio sinGiros) := by decide +kernel

private noncomputable def pg36Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-36-2.ped"
private theorem okpg36Y2 : pg36Y2.todas
    (Testigo.ver columnas pg36F.carta pg36T.inicio sinGiros) := by decide +kernel

private noncomputable def pg36Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-36-3.ped"
private theorem okpg36Y3 : pg36Y3.todas
    (Testigo.ver columnas pg36F.carta pg36T.inicio sinGiros) := by decide +kernel

private noncomputable def pg36Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-36-4.ped"
private theorem okpg36Y4 : pg36Y4.todas
    (Testigo.ver columnas pg36F.carta pg36T.inicio sinGiros) := by decide +kernel

noncomputable def pg36Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg36Y0) (bancoP pg36Y1)) (Coleccion.rama (bancoP pg36Y2) (Coleccion.rama (bancoP pg36Y3) (bancoP pg36Y4))))

theorem pg36Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg36M A 36) :
    Acredita (Excepcion A columnas) pg36Banco := by
  have a := listapg36F.menu reglaspg36G (M:=A) h
  have u := prodpg36T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg36Y0) (aceptaP z a u (no_gira _) okpg36Y1)) (acreditar (aceptaP z a u (no_gira _) okpg36Y2) (acreditar (aceptaP z a u (no_gira _) okpg36Y3) (aceptaP z a u (no_gira _) okpg36Y4))))

#print axioms pg36Verificado

end Particion592.Nucleo.Caso5
