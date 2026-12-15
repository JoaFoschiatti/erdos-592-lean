import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg44extra : Nat := tomaNumero% "datos/P5-44.extra"
noncomputable def pg44M : Mundo := presenta baseL 44 pg44extra

private noncomputable def pg44G : Grupo := tomaGrupo% "datos/P5-44.serie"
private theorem pg44Gf0 : pg44G.t.bien pg44M.n pg44M.w := by decide +kernel
private theorem pg44Gf1 : buscar pg44M pg44G.b pg44G.mascara pg44G.t.a pg44G.d.a pg44G.a := by decide +kernel
private theorem pg44Gf2 : buscar pg44M pg44G.b pg44G.mascara pg44G.t.b pg44G.d.b pg44G.l := by decide +kernel
private theorem pg44Gf3 : buscar pg44M pg44G.b pg44G.mascara pg44G.t.c pg44G.d.c pg44G.c := by decide +kernel
private theorem pg44Gf4 : enlaza pg44M pg44G.t pg44G.d 1 pg44G.u := by decide +kernel
private theorem pg44Gf5 : enlaza pg44M pg44G.t pg44G.d 2 pg44G.v := by decide +kernel
private theorem pg44Gf6 : enlaza pg44M pg44G.t pg44G.d 3 pg44G.w := by decide +kernel
private theorem reglaspg44G : Reglas pg44M pg44G :=
  ⟨pg44Gf0,pg44Gf1,pg44Gf2,pg44Gf3,pg44Gf4,pg44Gf5,pg44Gf6⟩

private noncomputable def pg44F : Placa := tomaPlaca% "datos/P5-44.placa"
private theorem pg44Ff0 : pg44F.normal := by decide +kernel
private theorem pg44Ff1 : sinLetras pg44F.n pg44F.nodos := by decide +kernel
private theorem pg44Ff2 : pg44F.giros := by decide +kernel
private theorem pg44Ff3 : seguidas pg44F.m pg44F.nodos pg44F.cola pg44F.reforzar := by decide +kernel
private theorem pg44Ff4 : presenteEn pg44F.n pg44F.nodos pg44F.pago pg44F.acierto := by decide +kernel
private theorem pg44Ff5 : presenteEn pg44F.n pg44F.nodos pg44F.falta pg44F.fallo := by decide +kernel
private theorem pg44Ff6 : buscar pg44M pg44G.b pg44G.mascara pg44F.idiomas pg44F.destinos pg44F.busqueda := by decide +kernel
private theorem pg44Ff7 : saltos pg44M pg44F.n pg44F.nodos pg44F.falta pg44F.idiomas pg44F.destinos := by decide +kernel
private theorem pg44Ff8 : bordes pg44M.n pg44F.n pg44G.t pg44F.nodos pg44F.pago pg44F.cola := by decide +kernel
private theorem pg44Ff9 : pg44F.publica := by decide +kernel
private theorem listapg44F : Lista pg44M pg44G pg44F :=
  ⟨pg44Ff0,pg44Ff1,pg44Ff2,pg44Ff3,pg44Ff4,pg44Ff5,pg44Ff6,pg44Ff7,pg44Ff8,pg44Ff9⟩

private noncomputable def pg44T : TablaProducto := tomaProducto% "datos/P5-44.prod"
private theorem pg44Tf0 : pg44M.w=28 := by decide +kernel
private theorem pg44Tf1 : acaba pg44M.n pg44T.t := by decide +kernel
private theorem pg44Tf2 : registro pg44M.m pg44T.inicio.cant pg44T.t pg44T.inicio.datos := by decide +kernel
private theorem pg44Tf3 : indica pg44M.m pg44T.lista pg44T.inicio.control := by decide +kernel
private theorem pg44Tf4 : carga pg44M.m pg44T.lista pg44T.t pg44T.v pg44T.completar := by decide +kernel
private theorem pg44Tf5 : buscar pg44M pg44T.b pg44T.mascara pg44T.t.a pg44T.d.x pg44T.da := by decide +kernel
private theorem pg44Tf6 : buscar pg44M pg44T.b pg44T.mascara pg44T.t.b pg44T.d.y pg44T.db := by decide +kernel
private theorem pg44Tf7 : enLetra pg44M pg44T.t pg44T.d 1 pg44T.uno := by decide +kernel
private theorem pg44Tf8 : enLetra pg44M pg44T.t pg44T.d 2 pg44T.dos := by decide +kernel
private theorem pg44Tf9 : enLetra pg44M pg44T.t pg44T.d 3 pg44T.tres := by decide +kernel
private theorem pg44Tf10 : porTres pg44M pg44T.t pg44T.v pg44T.d pg44T.separador := by decide +kernel
private theorem prodpg44T : Probada pg44M pg44T :=
  ⟨pg44Tf0,pg44Tf1,pg44Tf2,pg44Tf3,pg44Tf4,pg44Tf5,pg44Tf6,pg44Tf7,pg44Tf8,pg44Tf9,pg44Tf10⟩

private noncomputable def pg44Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-44-0.ped"
private theorem okpg44Y0 : pg44Y0.todas
    (Testigo.ver columnas pg44F.carta pg44T.inicio sinGiros) := by decide +kernel

private noncomputable def pg44Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-44-1.ped"
private theorem okpg44Y1 : pg44Y1.todas
    (Testigo.ver columnas pg44F.carta pg44T.inicio sinGiros) := by decide +kernel

private noncomputable def pg44Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-44-2.ped"
private theorem okpg44Y2 : pg44Y2.todas
    (Testigo.ver columnas pg44F.carta pg44T.inicio sinGiros) := by decide +kernel

private noncomputable def pg44Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-44-3.ped"
private theorem okpg44Y3 : pg44Y3.todas
    (Testigo.ver columnas pg44F.carta pg44T.inicio sinGiros) := by decide +kernel

noncomputable def pg44Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg44Y0) (bancoP pg44Y1)) (Coleccion.rama (bancoP pg44Y2) (bancoP pg44Y3)))

theorem pg44Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg44M A 44) :
    Acredita (Excepcion A columnas) pg44Banco := by
  have a := listapg44F.menu reglaspg44G (M:=A) h
  have u := prodpg44T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg44Y0) (aceptaP z a u (no_gira _) okpg44Y1)) (acreditar (aceptaP z a u (no_gira _) okpg44Y2) (aceptaP z a u (no_gira _) okpg44Y3)))

#print axioms pg44Verificado

end Particion592.Nucleo.Caso5
