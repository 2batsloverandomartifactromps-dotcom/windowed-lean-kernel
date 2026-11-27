module
prelude
public import Diamond.Left
public import Diamond.Right
public theorem Diamond.join (P : Prop) (p : P) : P := Diamond.left P (Diamond.right P p)
